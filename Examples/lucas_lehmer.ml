(* ========================================================================= *)
(* The Lucas-Lehmer test.                                                    *)
(* ========================================================================= *)

needs "Library/iter.ml";;
needs "Library/pocklington.ml";;
needs "Library/floor.ml";;
needs "Multivariate/vectors.ml";;
needs "100/sqrt.ml";;

(* ------------------------------------------------------------------------- *)
(* Relate real powers to iteration.                                          *)
(* ------------------------------------------------------------------------- *)

let REAL_POW_ITER = Miz3_inline.prove
 (`!x n. x pow n = ITER n (\y. x * y) (&1)`,
  ("@binding:Examples/lucas_lehmer.ml:15:4:REAL_POW_ITER:0", {miz|forall x n. x pow n = ITER n (\y. x * y) (&1)
proof
  let x be real;
  x pow 0 = ITER 0 (\y. x * y) (&1) [base] by ASM_REWRITE_TAC [ITER; real_pow];
  now [step]
    let n be num;
    assume x pow n = ITER n (\y. x * y) (&1) [hyp];
    thus x pow SUC n = ITER (SUC n) (\y. x * y) (&1) by ASM_REWRITE_TAC [ITER; real_pow], hyp;
  end;
qed by INDUCT_TAC, base, step;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Basic definition of the Lucas-Lehmer sequence. To avoid troubles with     *)
(* cutoff subtraction and keep things in N we use m^2 + (p - 2) not m^2 - 2. *)
(* ------------------------------------------------------------------------- *)

let llseq = define
 `llseq p 0 = 4 MOD p /\
  llseq p (SUC n) = ((llseq p n) EXP 2 + (p - 2)) MOD p`;;

(* ------------------------------------------------------------------------- *)
(* Closed form for the Lucas-Lehmer sequence.                                *)
(* ------------------------------------------------------------------------- *)

let LLSEQ_CLOSEDFORM = Miz3_inline.prove
 (`!p n. ~(p = 0)
         ==> ?x. llseq p n = x MOD p /\
                 &x = (&2 + sqrt(&3)) pow (2 EXP n) +
                      (&2 - sqrt(&3)) pow (2 EXP n)`,
  ("@binding:Examples/lucas_lehmer.ml:33:4:LLSEQ_CLOSEDFORM:0", {miz|!p n. (~(p = 0)
==> (exists x.
         llseq p n = x MOD p /\
         &x =
         (&2 + sqrt (&3)) pow (2 EXP n) +
         (&2 - sqrt (&3)) pow (2 EXP n)))
proof
  forall p.
      ~(p = 0)
      ==> (forall n.
               exists x.
                   llseq p n = x MOD p /\
                   &x =
                   (&2 + sqrt (&3)) pow (2 EXP n) +
                   (&2 - sqrt (&3)) pow (2 EXP n)) [sufficient]
  proof
    let p be num;
    assume ~(p = 0) [hyp];
    exists x.
        llseq p 0 = x MOD p /\
        &x =
        (&2 + sqrt (&3)) pow (2 EXP 0) + (&2 - sqrt (&3)) pow (2 EXP 0) [base]
    proof
      take 4;
    qed by (REWRITE_TAC [llseq; EXP] THEN REAL_ARITH_TAC), hyp;
    now [step]
      let n be num;
      assume exists x.
          llseq p n = x MOD p /\
          &x =
          (&2 + sqrt (&3)) pow (2 EXP n) + (&2 - sqrt (&3)) pow (2 EXP n) [hyp2];
      thus exists x.
          llseq p (SUC n) = x MOD p /\
          &x =
          (&2 + sqrt (&3)) pow (2 EXP SUC n) +
          (&2 - sqrt (&3)) pow (2 EXP SUC n)
      proof
        now [sufficient2]
          let x be num;
          assume llseq p n = x MOD p [hyp3];
          assume &x = (&2 + sqrt (&3)) pow (2 EXP n) + (&2 - sqrt (&3)) pow (2 EXP n) [hyp4];
          thus exists x.
              llseq p (SUC n) = x MOD p /\
              &x =
              (&2 + sqrt (&3)) pow (2 EXP SUC n) +
              (&2 - sqrt (&3)) pow (2 EXP SUC n)
          proof
            take x EXP 2 - 2;
            ((x MOD p) EXP 2 + p - 2) MOD p = (x EXP 2 - 2) MOD p /\
            &(x EXP 2 - 2) =
            (&2 + sqrt (&3)) pow (2 EXP SUC n) + (&2 - sqrt (&3)) pow (2 EXP SUC n) [sufficient3]
            proof
              2 <= x EXP 2 [fact]
              proof
                &2 <= &2 + sqrt (&3) [branch] by SIMP_TAC [REAL_LE_ADDR; SQRT_POS_LE; REAL_POS];
                (&2 + sqrt (&3)) pow 1 <= (&2 + sqrt (&3)) pow (2 EXP n) [branch2]
                proof
                  &0 <= sqrt (&3) [sufficient18] by SIMP_TAC [SQRT_POS_LE; REAL_POS];
                  &1 <= &2 + sqrt (&3) [sufficient17] by MATCH_MP_TAC (REAL_ARITH `&0 <= x ==> &1 <= &2 + x`), sufficient18;
                  &1 <= &2 + sqrt (&3) /\ 1 <= 2 EXP n [sufficient16] by SIMP_TAC [LE_1; EXP_EQ_0; ARITH_EQ], hyp, hyp3, hyp4, sufficient17;
                qed by MATCH_MP_TAC REAL_POW_MONO, sufficient16;
                &0 <= (&2 - sqrt (&3)) pow (2 EXP n) [branch3]
                proof
                  &0 <= &2 /\ &3 <= &2 pow 2 [sufficient21] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp, hyp3, hyp4;
                  sqrt (&3) <= &2 [sufficient20] by MATCH_MP_TAC REAL_LE_LSQRT, sufficient21;
                  &0 <= &2 - sqrt (&3) [sufficient19] by REWRITE_TAC [REAL_SUB_LE], sufficient20;
                qed by MATCH_MP_TAC REAL_POW_LE, sufficient19;
                &2 <= &2 + sqrt (&3) /\
                (&2 + sqrt (&3)) pow 1 <= (&2 + sqrt (&3)) pow (2 EXP n) /\
                &0 <= (&2 - sqrt (&3)) pow (2 EXP n) [sufficient15] by REPEAT CONJ_TAC, hyp, hyp3, hyp4, branch, branch2, branch3;
                &2 <= (&2 + sqrt (&3)) pow (2 EXP n) + (&2 - sqrt (&3)) pow (2 EXP n) [sufficient14] by MATCH_MP_TAC
                  (REAL_ARITH
                     `x <= y /\ y pow 1 <= y pow n /\ &0 <= z pow n
                      ==> x <= y pow n + z pow n`), sufficient15;
                2 <= x [sufficient13] by ASM_REWRITE_TAC [GSYM REAL_OF_NUM_LE], hyp, hyp3, hyp4, sufficient14;
                2 EXP 2 <= x EXP 2 [sufficient12] by REWRITE_TAC [EXP_MONO_LE; ARITH_EQ], sufficient13;
              qed by MATCH_MP_TAC (ARITH_RULE `2 EXP 2 <= x ==> 2 <= x`), sufficient12;
              thus ((x MOD p) EXP 2 + p - 2) MOD p = (x EXP 2 - 2) MOD p
              proof
                cases;
                suppose p = 1 [case_hyp];
                qed by ASM_REWRITE_TAC [MOD_1], case_hyp;
                suppose ~(p = 1) [case_hyp2];
                  ((x MOD p) EXP 2 + p - 2) MOD p = (x EXP 2 + p - 2) MOD p /\
                  (x EXP 2 + p - 2) MOD p = (x EXP 2 - 2) MOD p [sufficient10]
                  proof
                    thus ((x MOD p) EXP 2 + p - 2) MOD p = (x EXP 2 + p - 2) MOD p by (ONCE_REWRITE_TAC [GSYM MOD_ADD_MOD] THEN ASM_MESON_TAC [MOD_EXP_MOD]), hyp, hyp3, hyp4, fact, case_hyp2;
                    thus (x EXP 2 + p - 2) MOD p = (x EXP 2 - 2) MOD p
                    proof
                      (x EXP 2 - 2 + p) MOD p = (x EXP 2 - 2) MOD p [sufficient11] by (ONCE_REWRITE_TAC [GSYM MOD_ADD_MOD] THEN ASM_SIMP_TAC [MOD_REFL; ADD_CLAUSES; MOD_MOD_REFL]), hyp, hyp3, hyp4, fact, case_hyp2;
                    qed by ASM_SIMP_TAC
                      [ARITH_RULE
                         `2 <= x /\ ~(p = 0) /\ ~(p = 1) ==> x + p - 2 = (x - 2) + p`], hyp, hyp3, hyp4, fact, case_hyp2, sufficient11;
                  end;
                qed by TRANS_TAC EQ_TRANS `(x EXP 2 + (p - 2)) MOD p`, hyp, hyp3, hyp4, fact, case_hyp2, sufficient10;
              end;
              thus &(x EXP 2 - 2) =
              (&2 + sqrt (&3)) pow (2 EXP SUC n) + (&2 - sqrt (&3)) pow (2 EXP SUC n)
              proof
                ((&2 + sqrt (&3)) pow (2 EXP n) pow 2 +
                 (&2 - sqrt (&3)) pow (2 EXP n) pow 2 +
                 &2 * &1 pow (2 EXP n)) -
                &2 =
                (&2 + sqrt (&3)) pow (2 EXP n) pow 2 +
                (&2 - sqrt (&3)) pow (2 EXP n) pow 2 [sufficient9] by (REWRITE_TAC [REAL_POW_ONE] THEN CONV_TAC REAL_RING), hyp, hyp3, hyp4, fact;
                ((&2 + sqrt (&3)) pow (2 EXP n) pow 2 +
                 (&2 - sqrt (&3)) pow (2 EXP n) pow 2 +
                 &2 * (&4 - &3) pow (2 EXP n)) -
                &2 =
                (&2 + sqrt (&3)) pow (2 EXP n) pow 2 +
                (&2 - sqrt (&3)) pow (2 EXP n) pow 2 [sufficient8] by CONV_TAC REAL_RAT_REDUCE_CONV, hyp, hyp3, hyp4, fact, sufficient9;
                ((&2 + sqrt (&3)) pow (2 EXP n) pow 2 +
                 (&2 - sqrt (&3)) pow (2 EXP n) pow 2 +
                 &2 * (&4 - &3) pow (2 EXP n)) -
                &2 =
                (&2 + sqrt (&3)) pow (2 EXP n) pow (2 EXP 1) +
                (&2 - sqrt (&3)) pow (2 EXP n) pow (2 EXP 1) [sufficient7] by CONV_TAC NUM_REDUCE_CONV, hyp, hyp3, hyp4, fact, sufficient8;
                ((&2 + sqrt (&3)) pow (2 EXP n) pow 2 +
                 (&2 - sqrt (&3)) pow (2 EXP n) pow 2 +
                 &2 * (&4 - sqrt (&3) pow 2) pow (2 EXP n)) -
                &2 =
                (&2 + sqrt (&3)) pow (2 EXP n * 2 EXP 1) +
                (&2 - sqrt (&3)) pow (2 EXP n * 2 EXP 1) [sufficient6] by REWRITE_TAC [REAL_SQRT_POW_2; REAL_ABS_NUM; GSYM REAL_POW_POW], sufficient7;
                ((&2 + sqrt (&3)) pow (2 EXP n) pow 2 +
                 (&2 - sqrt (&3)) pow (2 EXP n) pow 2 +
                 &2 * ((&2 + sqrt (&3)) * (&2 - sqrt (&3))) pow (2 EXP n)) -
                &2 =
                (&2 + sqrt (&3)) pow (2 EXP n * 2 EXP 1) +
                (&2 - sqrt (&3)) pow (2 EXP n * 2 EXP 1) [sufficient5] by REWRITE_TAC [REAL_ARITH `(&2 + s) * (&2 - s) = &4 - s pow 2`], sufficient6;
                ((&2 + sqrt (&3)) pow (2 EXP n) + (&2 - sqrt (&3)) pow (2 EXP n)) pow 2 -
                &2 =
                (&2 + sqrt (&3)) pow (2 EXP SUC n) + (&2 - sqrt (&3)) pow (2 EXP SUC n) [sufficient4] by REWRITE_TAC
                  [ADD1;
                  EXP_ADD;
                  GSYM REAL_POW_MUL;
                  REAL_ARITH `(x + y) pow 2 = x pow 2 + y pow 2 + &2 * x * y`], sufficient5;
              qed by ASM_SIMP_TAC [GSYM REAL_OF_NUM_SUB; GSYM REAL_OF_NUM_POW], hyp, hyp3, hyp4, fact, sufficient4;
            end;
          qed by ASM_REWRITE_TAC [llseq], hyp, hyp3, hyp4, sufficient3;
        end;
      qed by FIRST_X_ASSUM (X_CHOOSE_THEN `x:num` STRIP_ASSUME_TAC), hyp, hyp2, sufficient2;
    end;
  qed by INDUCT_TAC, base, step;
qed by REWRITE_TAC [RIGHT_FORALL_IMP_THM], sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The main Lucas-Lehmer theorem.                                            *)
(* ------------------------------------------------------------------------- *)

let LUCAS_LEHMER = Miz3_inline.prove
 (`!p. 2 <= p /\ llseq (2 EXP p - 1) (p - 2) = 0 ==> prime(2 EXP p - 1)`,
  ("@binding:Examples/lucas_lehmer.ml:81:4:LUCAS_LEHMER:0", {miz|!(p:num).
    2 <= (p:num) /\
    (llseq:num->num->num) (2 EXP (p:num) - 1) ((p:num) - 2) = 0
    ==> (prime:num->bool) (2 EXP (p:num) - 1) [1]
proof
  !(p:num).
      (llseq:num->num->num) (2 EXP (p:num) - 1) ((p:num) - 2) = 0
      ==> 2 <= (p:num)
      ==> (prime:num->bool) (2 EXP (p:num) - 1) [2]
  proof
    let p be num;
    assume (llseq:num->num->num) (2 EXP (p:num) - 1) ((p:num) - 2) = 0 [3];
    assume 2 <= (p:num) [4];
    if 2 = 0 then 2 = 0 ==> (p:num) = 0 else 2 = 1 \/ 2 <= (p:num) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_ARITH_TAC),4,3;
    2 EXP 2 <= 2 EXP (p:num) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE_EXP]),4,3,5;
    2 <= 2 EXP (p:num) - 1 [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "2 EXP 2 <= x ==> 2 <= x - 1"))),4,3,6;
    2 <= 2 EXP (p:num) - 1
    ==> ~(2 EXP (p:num) - 1 = 0) /\
    ~(2 EXP (p:num) - 1 = 1) /\
    ~(?(p':num).
    (prime:num->bool) (p':num) /\
    (num_divides:num->num->bool) (p':num) (2 EXP (p:num) - 1) /\
    (p':num) EXP 2 <= 2 EXP (p:num) - 1) [8]
    proof
      assume 2 <= 2 EXP (p:num) - 1 [9];
      ~(2 EXP (p:num) - 1 = 1)
      ==> ~(2 EXP (p:num) - 1 = 0)
      ==> ~(?(p':num).
                (prime:num->bool) (p':num) /\
                (num_divides:num->num->bool) (p':num)
                (2 EXP (p:num) - 1) /\
                (p':num) EXP 2 <= 2 EXP (p:num) - 1) [10]
      proof
        assume ~(2 EXP (p:num) - 1 = 1) [11];
        assume ~(2 EXP (p:num) - 1 = 0) [12];
        !(q:num).
            (q:num) EXP 2 <= 2 EXP (p:num) - 1
            ==> (num_divides:num->num->bool) (q:num)
                (2 EXP (p:num) - 1)
            ==> (prime:num->bool) (q:num)
            ==> (F:bool) [13]
        proof
          let q be num;
          assume (q:num) EXP 2 <= 2 EXP (p:num) - 1 [14];
          assume (num_divides:num->num->bool) (q:num)
                 (2 EXP (p:num) - 1) [15];
          assume (prime:num->bool) (q:num) [16];
          2 <= (q:num) ==> (F:bool) [17]
          proof
            assume 2 <= (q:num) [18];
            ~((q:num) = 0) ==> (F:bool) [19]
            proof
              assume ~((q:num) = 0) [20];
              !(equiv:real->real->bool).
                  (\(x:real) (y:real).
                       ?(a:real) (b:real).
                           (integer:real->bool) (a:real) /\
                           (integer:real->bool) (b:real) /\
                           (real_sub:real->real->real) (x:real)
                           (y:real) =
                           (real_mul:real->real->real)
                           ((real_add:real->real->real) (a:real)
                           ((real_mul:real->real->real) (b:real)
                           ((sqrt:real->real)
                           ((real_of_num:num->real)3))))
                           ((real_of_num:num->real)(q:num))) =
                  (equiv:real->real->bool)
                  ==> (F:bool) [21]
              proof
                let equiv be real->real->bool;
                assume (\(x:real) (y:real).
                            ?(a:real) (b:real).
                                (integer:real->bool) (a:real) /\
                                (integer:real->bool) (b:real) /\
                                (real_sub:real->real->real) (x:real)
                                (y:real) =
                                (real_mul:real->real->real)
                                ((real_add:real->real->real) (a:real)
                                ((real_mul:real->real->real) (b:real)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3))))
                                ((real_of_num:num->real)(q:num))) =
                       (equiv:real->real->bool) [22];
                !(x:real).
                    ?(a:real) (b:real).
                        (integer:real->bool) (a:real) /\
                        (integer:real->bool) (b:real) /\
                        (real_sub:real->real->real) (x:real) (x:real) =
                        (real_mul:real->real->real)
                        ((real_add:real->real->real) (a:real)
                        ((real_mul:real->real->real) (b:real)
                        ((sqrt:real->real) ((real_of_num:num->real)3))))
                        ((real_of_num:num->real)(q:num)) [23]
                proof
                  let x be real;
                  (real_sub:real->real->real) (x:real) (x:real) =
                  (real_mul:real->real->real)
                  ((real_add:real->real->real)
                   ((real_of_num:num->real)0)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)0)
                  ((sqrt:real->real) ((real_of_num:num->real)3))))
                  ((real_of_num:num->real)(q:num)) [24]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,3,9,12,11,16,15,14,18,20,22;
                  (integer:real->bool) ((real_of_num:num->real)0) /\
                  (integer:real->bool) ((real_of_num:num->real)0) /\
                  (real_sub:real->real->real) (x:real) (x:real) =
                  (real_mul:real->real->real)
                  ((real_add:real->real->real)
                   ((real_of_num:num->real)0)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)0)
                  ((sqrt:real->real) ((real_of_num:num->real)3))))
                  ((real_of_num:num->real)(q:num)) [25]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INTEGER_CLOSED]),4,3,9,12,11,16,15,14,18,20,22,24;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (EXISTS_TAC (parse_term "&0"))),4,3,9,12,11,16,15,14,18,20,22,25;
                !(x:real). (equiv:real->real->bool) (x:real) (x:real) [26]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),4,3,9,12,11,16,15,14,18,20,22,23;
                !(x:real).
                    ((x:real) == (x:real)) (equiv:real->real->bool) [27]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [cong]),4,3,9,12,11,16,15,14,18,20,22,26;
                (!(x:real).
                     ((x:real) == (x:real)) (equiv:real->real->bool))
                ==> (F:bool) [28]
                proof
                  assume !(x:real).
                             ((x:real) == (x:real))
                             (equiv:real->real->bool) [29];
                  !(x:real) (y:real).
                      (?(a:real) (b:real).
                           (integer:real->bool) (a:real) /\
                           (integer:real->bool) (b:real) /\
                           (real_sub:real->real->real) (x:real)
                           (y:real) =
                           (real_mul:real->real->real)
                           ((real_add:real->real->real) (a:real)
                           ((real_mul:real->real->real) (b:real)
                           ((sqrt:real->real)
                           ((real_of_num:num->real)3))))
                           ((real_of_num:num->real)(q:num)))
                      ==> (?(a:real) (b:real).
                               (integer:real->bool) (a:real) /\
                               (integer:real->bool) (b:real) /\
                               (real_sub:real->real->real) (y:real)
                               (x:real) =
                               (real_mul:real->real->real)
                               ((real_add:real->real->real) (a:real)
                               ((real_mul:real->real->real) (b:real)
                               ((sqrt:real->real)
                               ((real_of_num:num->real)3))))
                               ((real_of_num:num->real)(q:num))) [30]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC
  [INTEGER_CLOSED;
  REAL_ARITH
    (parse_term
       "x - y:real = (a + b * s) * q ==> y - x = (--a + --b * s) * q")]),4,3,9,12,11,16,15,14,18,20,22,29;
                  !(x:real) (y:real).
                      (equiv:real->real->bool) (x:real) (y:real)
                      ==> (equiv:real->real->bool) (y:real) (x:real) [31]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),4,3,9,12,11,16,15,14,18,20,22,29,30;
                  !(x:real) (y:real).
                      ((x:real) == (y:real)) (equiv:real->real->bool)
                      ==> ((y:real) == (x:real))
                          (equiv:real->real->bool) [32]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [cong]),4,3,9,12,11,16,15,14,18,20,22,29,31;
                  !(x:real) (y:real).
                      ((x:real) == (y:real)) (equiv:real->real->bool) =
                      ((y:real) == (x:real)) (equiv:real->real->bool) [33]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON []
     (parse_term "(!x y. P x y ==> P y x) ==> (!x y. P x y <=> P y x)"))),4,3,9,12,11,16,15,14,18,20,22,29,32;
                  (!(x:real) (y:real).
                       ((x:real) == (y:real)) (equiv:real->real->bool) =
                       ((y:real) == (x:real)) (equiv:real->real->bool))
                  ==> (F:bool) [34]
                  proof
                    assume !(x:real) (y:real).
                               ((x:real) == (y:real))
                               (equiv:real->real->bool) =
                               ((y:real) == (x:real))
                               (equiv:real->real->bool) [35];
                    !(x:real) (y:real) (z:real).
                        (?(a:real) (b:real).
                             (integer:real->bool) (a:real) /\
                             (integer:real->bool) (b:real) /\
                             (real_sub:real->real->real) (x:real)
                             (y:real) =
                             (real_mul:real->real->real)
                             ((real_add:real->real->real) (a:real)
                             ((real_mul:real->real->real) (b:real)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3))))
                             ((real_of_num:num->real)(q:num))) /\
                        (?(a:real) (b:real).
                             (integer:real->bool) (a:real) /\
                             (integer:real->bool) (b:real) /\
                             (real_sub:real->real->real) (y:real)
                             (z:real) =
                             (real_mul:real->real->real)
                             ((real_add:real->real->real) (a:real)
                             ((real_mul:real->real->real) (b:real)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3))))
                             ((real_of_num:num->real)(q:num)))
                        ==> (?(a:real) (b:real).
                                 (integer:real->bool) (a:real) /\
                                 (integer:real->bool) (b:real) /\
                                 (real_sub:real->real->real) (x:real)
                                 (z:real) =
                                 (real_mul:real->real->real)
                                 ((real_add:real->real->real) (a:real)
                                 ((real_mul:real->real->real) (b:real)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3))))
                                 ((real_of_num:num->real)(q:num))) [36]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC
  [INTEGER_CLOSED;
  REAL_ARITH
    (parse_term
       "x - y = (a + b * s) * q /\\\n       y - z = (a' + b' * s) * q\n       ==> x - z:real = ((a + a') + (b + b') * s) * q")]),4,3,9,12,11,16,15,14,18,20,22,29,35;
                    !(x:real) (y:real) (z:real).
                        (equiv:real->real->bool) (x:real) (y:real) /\
                        (equiv:real->real->bool) (y:real) (z:real)
                        ==> (equiv:real->real->bool) (x:real) (z:real) [37]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),4,3,9,12,11,16,15,14,18,20,22,29,35,36;
                    !(x:real) (y:real) (z:real).
                        ((x:real) == (y:real)) (equiv:real->real->bool) /\
                        ((y:real) == (z:real)) (equiv:real->real->bool)
                        ==> ((x:real) == (z:real))
                            (equiv:real->real->bool) [38]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [cong]),4,3,9,12,11,16,15,14,18,20,22,29,35,37;
                    (!(x:real) (y:real) (z:real).
                         ((x:real) == (y:real))
                         (equiv:real->real->bool) /\
                         ((y:real) == (z:real))
                         (equiv:real->real->bool)
                         ==> ((x:real) == (z:real))
                             (equiv:real->real->bool))
                    ==> (F:bool) [39]
                    proof
                      assume !(x:real) (y:real) (z:real).
                                 ((x:real) == (y:real))
                                 (equiv:real->real->bool) /\
                                 ((y:real) == (z:real))
                                 (equiv:real->real->bool)
                                 ==> ((x:real) == (z:real))
                                     (equiv:real->real->bool) [40];
                      (real_pow:real->num->real)
                      ((real_add:real->real->real)
                       ((real_of_num:num->real)2)
                      ((sqrt:real->real) ((real_of_num:num->real)3)))
                      0 =
                      (real_add:real->real->real)
                      ((real_of_num:num->real)1)
                      ((real_mul:real->real->real)
                       ((real_of_num:num->real)0)
                      ((sqrt:real->real) ((real_of_num:num->real)3))) [41]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,3,9,12,11,16,15,14,18,20,22,29,35,40;
                      ?(a:num) (b:num).
                          (real_pow:real->num->real)
                          ((real_add:real->real->real)
                           ((real_of_num:num->real)2)
                          ((sqrt:real->real)
                          ((real_of_num:num->real)3)))
                          0 =
                          (real_add:real->real->real)
                          ((real_of_num:num->real)(a:num))
                          ((real_mul:real->real->real)
                           ((real_of_num:num->real)(b:num))
                          ((sqrt:real->real)
                          ((real_of_num:num->real)3))) [42]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "1"; parse_term "0"]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,41;
                      !(k:num).
                          (?(a:num) (b:num).
                               (real_pow:real->num->real)
                               ((real_add:real->real->real)
                                ((real_of_num:num->real)2)
                               ((sqrt:real->real)
                               ((real_of_num:num->real)3)))
                               (k:num) =
                               (real_add:real->real->real)
                               ((real_of_num:num->real)(a:num))
                               ((real_mul:real->real->real)
                                ((real_of_num:num->real)(b:num))
                               ((sqrt:real->real)
                               ((real_of_num:num->real)3))))
                          ==> (?(a:num) (b:num).
                                   (real_pow:real->num->real)
                                   ((real_add:real->real->real)
                                    ((real_of_num:num->real)2)
                                   ((sqrt:real->real)
                                   ((real_of_num:num->real)3)))
                                   ((SUC:num->num) (k:num)) =
                                   (real_add:real->real->real)
                                   ((real_of_num:num->real)(a:num))
                                   ((real_mul:real->real->real)
                                    ((real_of_num:num->real)(b:num))
                                   ((sqrt:real->real)
                                   ((real_of_num:num->real)3)))) [43]
                      proof
                        let k be num;
                        assume ?(a:num) (b:num).
                                   (real_pow:real->num->real)
                                   ((real_add:real->real->real)
                                    ((real_of_num:num->real)2)
                                   ((sqrt:real->real)
                                   ((real_of_num:num->real)3)))
                                   (k:num) =
                                   (real_add:real->real->real)
                                   ((real_of_num:num->real)(a:num))
                                   ((real_mul:real->real->real)
                                    ((real_of_num:num->real)(b:num))
                                   ((sqrt:real->real)
                                   ((real_of_num:num->real)3))) [44];
                        !(a:num).
                            (?(b:num).
                                 (real_pow:real->num->real)
                                 ((real_add:real->real->real)
                                  ((real_of_num:num->real)2)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3)))
                                 (k:num) =
                                 (real_add:real->real->real)
                                 ((real_of_num:num->real)(a:num))
                                 ((real_mul:real->real->real)
                                  ((real_of_num:num->real)(b:num))
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3))))
                            ==> (?(a:num) (b:num).
                                     (real_pow:real->num->real)
                                     ((real_add:real->real->real)
                                      ((real_of_num:num->real)2)
                                     ((sqrt:real->real)
                                     ((real_of_num:num->real)3)))
                                     ((SUC:num->num) (k:num)) =
                                     (real_add:real->real->real)
                                     ((real_of_num:num->real)(a:num))
                                     ((real_mul:real->real->real)
                                      ((real_of_num:num->real)(b:num))
                                     ((sqrt:real->real)
                                     ((real_of_num:num->real)3)))) [45]
                        proof
                          let a be num;
                          !(b:num).
                              (real_pow:real->num->real)
                              ((real_add:real->real->real)
                               ((real_of_num:num->real)2)
                              ((sqrt:real->real)
                              ((real_of_num:num->real)3)))
                              (k:num) =
                              (real_add:real->real->real)
                              ((real_of_num:num->real)(a:num))
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real)(b:num))
                              ((sqrt:real->real)
                              ((real_of_num:num->real)3)))
                              ==> (?(a:num) (b:num).
                                       (real_mul:real->real->real)
                                       ((real_add:real->real->real)
                                        ((real_of_num:num->real)2)
                                       ((sqrt:real->real)
                                       ((real_of_num:num->real)3)))
                                       ((real_pow:real->num->real)
                                        ((real_add:real->real->real)
                                         ((real_of_num:num->real)2)
                                        ((sqrt:real->real)
                                        ((real_of_num:num->real)3)))
                                       (k:num)) =
                                       (real_add:real->real->real)
                                       ((real_of_num:num->real)(a:num))
                                       ((real_mul:real->real->real)
                                        ((real_of_num:num->real)
                                        (b:num))
                                       ((sqrt:real->real)
                                       ((real_of_num:num->real)3)))) [46]
                          proof
                            let b be num;
                            (real_pow:real->num->real)
                            ((sqrt:real->real)
                            ((real_of_num:num->real)3))
                            2 =
                            (real_of_num:num->real)3
                            ==> (real_mul:real->real->real)
                                ((real_add:real->real->real)
                                 ((real_of_num:num->real)2)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3)))
                                ((real_add:real->real->real)
                                 ((real_of_num:num->real)(a:num))
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)(b:num))
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3)))) =
                                (real_add:real->real->real)
                                ((real_add:real->real->real)
                                 ((real_mul:real->real->real)
                                  ((real_of_num:num->real)2)
                                 ((real_of_num:num->real)(a:num)))
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)3)
                                ((real_of_num:num->real)(b:num))))
                                ((real_mul:real->real->real)
                                 ((real_add:real->real->real)
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)2)
                                  ((real_of_num:num->real)(b:num)))
                                 ((real_of_num:num->real)(a:num)))
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3))) [47]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC REAL_RING),4,3,9,12,11,16,15,14,18,20,22,29,35,40;
                            ((real_le:real->real->bool)
                             ((real_of_num:num->real)0)
                             ((real_of_num:num->real)3)
                             ==> (real_pow:real->num->real)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3))
                                 2 =
                                 (real_of_num:num->real)3)
                            ==> (real_mul:real->real->real)
                                ((real_add:real->real->real)
                                 ((real_of_num:num->real)2)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3)))
                                ((real_add:real->real->real)
                                 ((real_of_num:num->real)(a:num))
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)(b:num))
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3)))) =
                                (real_add:real->real->real)
                                ((real_add:real->real->real)
                                 ((real_mul:real->real->real)
                                  ((real_of_num:num->real)2)
                                 ((real_of_num:num->real)(a:num)))
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)3)
                                ((real_of_num:num->real)(b:num))))
                                ((real_mul:real->real->real)
                                 ((real_add:real->real->real)
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)2)
                                  ((real_of_num:num->real)(b:num)))
                                 ((real_of_num:num->real)(a:num)))
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3))) [48]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POS]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,47;
                            (real_mul:real->real->real)
                            ((real_add:real->real->real)
                             ((real_of_num:num->real)2)
                            ((sqrt:real->real)
                            ((real_of_num:num->real)3)))
                            ((real_add:real->real->real)
                             ((real_of_num:num->real)(a:num))
                            ((real_mul:real->real->real)
                             ((real_of_num:num->real)(b:num))
                            ((sqrt:real->real)
                            ((real_of_num:num->real)3)))) =
                            (real_add:real->real->real)
                            ((real_add:real->real->real)
                             ((real_mul:real->real->real)
                              ((real_of_num:num->real)2)
                             ((real_of_num:num->real)(a:num)))
                            ((real_mul:real->real->real)
                             ((real_of_num:num->real)3)
                            ((real_of_num:num->real)(b:num))))
                            ((real_mul:real->real->real)
                             ((real_add:real->real->real)
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real)2)
                              ((real_of_num:num->real)(b:num)))
                             ((real_of_num:num->real)(a:num)))
                            ((sqrt:real->real)
                            ((real_of_num:num->real)3))) [49]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "&3") SQRT_POW_2)),4,3,9,12,11,16,15,14,18,20,22,29,35,40,48;
                            (real_mul:real->real->real)
                            ((real_add:real->real->real)
                             ((real_of_num:num->real)2)
                            ((sqrt:real->real)
                            ((real_of_num:num->real)3)))
                            ((real_add:real->real->real)
                             ((real_of_num:num->real)(a:num))
                            ((real_mul:real->real->real)
                             ((real_of_num:num->real)(b:num))
                            ((sqrt:real->real)
                            ((real_of_num:num->real)3)))) =
                            (real_add:real->real->real)
                            ((real_of_num:num->real)(2 * (a:num) +
                                                     3 * (b:num)))
                            ((real_mul:real->real->real)
                             ((real_of_num:num->real)(2 * (b:num) +
                                                      (a:num)))
                            ((sqrt:real->real)
                            ((real_of_num:num->real)3))) [50]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,49;
                            ?(a':num) (b':num).
                                (real_mul:real->real->real)
                                ((real_add:real->real->real)
                                 ((real_of_num:num->real)2)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3)))
                                ((real_add:real->real->real)
                                 ((real_of_num:num->real)(a:num))
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)(b:num))
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3)))) =
                                (real_add:real->real->real)
                                ((real_of_num:num->real)(a':num))
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)(b':num))
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3))) [51]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "2 * a + 3 * b"; parse_term "2 * b + a"]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,50;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,3,9,12,11,16,15,14,18,20,22,29,35,40,51;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_pow; LEFT_IMP_EXISTS_THM]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,46;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (X_CHOOSE_THEN (parse_term "a:num") MP_TAC)),4,3,9,12,11,16,15,14,18,20,22,29,35,40,44,45;
                      !(k:num).
                          ?(a:num) (b:num).
                              (real_pow:real->num->real)
                              ((real_add:real->real->real)
                               ((real_of_num:num->real)2)
                              ((sqrt:real->real)
                              ((real_of_num:num->real)3)))
                              (k:num) =
                              (real_add:real->real->real)
                              ((real_of_num:num->real)(a:num))
                              ((real_mul:real->real->real)
                               ((real_of_num:num->real)(b:num))
                              ((sqrt:real->real)
                              ((real_of_num:num->real)3))) [52]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),4,3,9,12,11,16,15,14,18,20,22,29,35,40,42,43;
                      (!(k:num).
                           ?(a:num) (b:num).
                               (real_pow:real->num->real)
                               ((real_add:real->real->real)
                                ((real_of_num:num->real)2)
                               ((sqrt:real->real)
                               ((real_of_num:num->real)3)))
                               (k:num) =
                               (real_add:real->real->real)
                               ((real_of_num:num->real)(a:num))
                               ((real_mul:real->real->real)
                                ((real_of_num:num->real)(b:num))
                               ((sqrt:real->real)
                               ((real_of_num:num->real)3))))
                      ==> (F:bool) [53]
                      proof
                        assume !(k:num).
                                   ?(a:num) (b:num).
                                       (real_pow:real->num->real)
                                       ((real_add:real->real->real)
                                        ((real_of_num:num->real)2)
                                       ((sqrt:real->real)
                                       ((real_of_num:num->real)3)))
                                       (k:num) =
                                       (real_add:real->real->real)
                                       ((real_of_num:num->real)(a:num))
                                       ((real_mul:real->real->real)
                                        ((real_of_num:num->real)
                                        (b:num))
                                       ((sqrt:real->real)
                                       ((real_of_num:num->real)3))) [54];
                        !(x:real) (y:real).
                            (?(a:real) (b:real).
                                 (integer:real->bool) (a:real) /\
                                 (integer:real->bool) (b:real) /\
                                 (real_sub:real->real->real) (x:real)
                                 (y:real) =
                                 (real_mul:real->real->real)
                                 ((real_add:real->real->real) (a:real)
                                 ((real_mul:real->real->real) (b:real)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3))))
                                 ((real_of_num:num->real)(q:num))) =
                            (?(a:real) (b:real).
                                 (integer:real->bool) (a:real) /\
                                 (integer:real->bool) (b:real) /\
                                 (real_sub:real->real->real)
                                 ((real_sub:real->real->real) (x:real)
                                 (y:real))
                                 ((real_of_num:num->real)0) =
                                 (real_mul:real->real->real)
                                 ((real_add:real->real->real) (a:real)
                                 ((real_mul:real->real->real) (b:real)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3))))
                                 ((real_of_num:num->real)(q:num))) [55]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [REAL_SUB_RZERO]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54;
                        !(x:real) (y:real).
                            (equiv:real->real->bool) (x:real) (y:real) =
                            (equiv:real->real->bool)
                            ((real_sub:real->real->real) (x:real)
                            (y:real))
                            ((real_of_num:num->real)0) [56]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,55;
                        !(x:real) (y:real).
                            ((x:real) == (y:real))
                            (equiv:real->real->bool) =
                            ((real_sub:real->real->real) (x:real)
                             (y:real) ==
                             (real_of_num:num->real)0)
                            (equiv:real->real->bool) [57]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [cong]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,56;
                        !(x:real) (y:real).
                            ((real_mul:real->real->real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3)))
                             ((real_sub:real->real->real) (x:real)
                             (y:real)) ==
                             (real_of_num:num->real)0)
                            (equiv:real->real->bool) =
                            ((real_sub:real->real->real) (x:real)
                             (y:real) ==
                             (real_of_num:num->real)0)
                            (equiv:real->real->bool) [58]
                        proof
                          let x y be real;
                          !(x:real).
                              ((real_mul:real->real->real)
                               ((real_add:real->real->real)
                                ((real_of_num:num->real)2)
                               ((sqrt:real->real)
                               ((real_of_num:num->real)3)))
                               (x:real) ==
                               (real_of_num:num->real)0)
                              (equiv:real->real->bool) =
                              ((x:real) == (real_of_num:num->real)0)
                              (equiv:real->real->bool) [59]
                          proof
                            let x be real;
                            !(u:real) (v:real).
                                (integer:real->bool) (u:real) /\
                                (integer:real->bool) (v:real) /\
                                (real_mul:real->real->real)
                                ((real_add:real->real->real)
                                 ((real_of_num:num->real)2)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3)))
                                (x:real) =
                                (real_mul:real->real->real)
                                ((real_add:real->real->real) (u:real)
                                ((real_mul:real->real->real) (v:real)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3))))
                                ((real_of_num:num->real)(q:num))
                                ==> (?(a:real) (b:real).
                                         (integer:real->bool) (a:real) /\
                                         (integer:real->bool) (b:real) /\
                                         (x:real) =
                                         (real_mul:real->real->real)
                                         ((real_add:real->real->real)
                                          (a:real)
                                         ((real_mul:real->real->real)
                                          (b:real)
                                         ((sqrt:real->real)
                                         ((real_of_num:num->real)3))))
                                         ((real_of_num:num->real)
                                         (q:num))) [60]
                            proof
                              let u v be real;
                              (integer:real->bool) (v:real)
                              ==> (integer:real->bool) (u:real)
                              ==> (real_mul:real->real->real)
                                  ((real_add:real->real->real)
                                   ((real_of_num:num->real)2)
                                  ((sqrt:real->real)
                                  ((real_of_num:num->real)3)))
                                  (x:real) =
                                  (real_mul:real->real->real)
                                  ((real_add:real->real->real) (u:real)
                                  ((real_mul:real->real->real) (v:real)
                                  ((sqrt:real->real)
                                  ((real_of_num:num->real)3))))
                                  ((real_of_num:num->real)(q:num))
                              ==> (?(a:real) (b:real).
                                       (integer:real->bool) (a:real) /\
                                       (integer:real->bool) (b:real) /\
                                       (x:real) =
                                       (real_mul:real->real->real)
                                       ((real_add:real->real->real)
                                        (a:real)
                                       ((real_mul:real->real->real)
                                        (b:real)
                                       ((sqrt:real->real)
                                       ((real_of_num:num->real)3))))
                                       ((real_of_num:num->real)(q:num))) [61]
                              proof
                                assume (integer:real->bool) (v:real) [62];
                                assume (integer:real->bool) (u:real) [63];
                                (real_mul:real->real->real)
                                ((real_add:real->real->real)
                                 ((real_of_num:num->real)2)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3)))
                                (x:real) =
                                (real_mul:real->real->real)
                                ((real_add:real->real->real) (u:real)
                                ((real_mul:real->real->real) (v:real)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3))))
                                ((real_of_num:num->real)(q:num))
                                ==> (?(a:real) (b:real).
                                         (integer:real->bool) (a:real) /\
                                         (integer:real->bool) (b:real) /\
                                         (x:real) =
                                         (real_mul:real->real->real)
                                         ((real_add:real->real->real)
                                          (a:real)
                                         ((real_mul:real->real->real)
                                          (b:real)
                                         ((sqrt:real->real)
                                         ((real_of_num:num->real)3))))
                                         ((real_of_num:num->real)
                                         (q:num))) [64]
                                proof
                                  assume (real_mul:real->real->real)
                                         ((real_add:real->real->real)
                                          ((real_of_num:num->real)2)
                                         ((sqrt:real->real)
                                         ((real_of_num:num->real)3)))
                                         (x:real) =
                                         (real_mul:real->real->real)
                                         ((real_add:real->real->real)
                                          (u:real)
                                         ((real_mul:real->real->real)
                                          (v:real)
                                         ((sqrt:real->real)
                                         ((real_of_num:num->real)3))))
                                         ((real_of_num:num->real)
                                         (q:num)) [65];
                                  (real_pow:real->num->real)
                                  ((sqrt:real->real)
                                  ((real_of_num:num->real)3))
                                  2 =
                                  (real_of_num:num->real)3
                                  ==> (real_mul:real->real->real)
                                      ((real_add:real->real->real)
                                       (u:real)
                                      ((real_mul:real->real->real)
                                       (v:real)
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)3))))
                                      ((real_of_num:num->real)(q:num)) =
                                      (real_mul:real->real->real)
                                      ((real_add:real->real->real)
                                       ((real_of_num:num->real)2)
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)3)))
                                      (x:real)
                                  ==> (x:real) =
                                      (real_mul:real->real->real)
                                      ((real_add:real->real->real)
                                       ((real_sub:real->real->real)
                                        ((real_mul:real->real->real)
                                         ((real_of_num:num->real)2)
                                        (u:real))
                                       ((real_mul:real->real->real)
                                        ((real_of_num:num->real)3)
                                       (v:real)))
                                      ((real_mul:real->real->real)
                                       ((real_sub:real->real->real)
                                        ((real_mul:real->real->real)
                                         ((real_of_num:num->real)2)
                                        (v:real))
                                       (u:real))
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)3))))
                                      ((real_of_num:num->real)(q:num)) [66]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC REAL_RING),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,63,62;
                                  ((real_le:real->real->bool)
                                   ((real_of_num:num->real)0)
                                   ((real_of_num:num->real)3)
                                   ==> (real_pow:real->num->real)
                                       ((sqrt:real->real)
                                       ((real_of_num:num->real)3))
                                       2 =
                                       (real_of_num:num->real)3)
                                  ==> (real_mul:real->real->real)
                                      ((real_add:real->real->real)
                                       (u:real)
                                      ((real_mul:real->real->real)
                                       (v:real)
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)3))))
                                      ((real_of_num:num->real)(q:num)) =
                                      (real_mul:real->real->real)
                                      ((real_add:real->real->real)
                                       ((real_of_num:num->real)2)
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)3)))
                                      (x:real)
                                  ==> (x:real) =
                                      (real_mul:real->real->real)
                                      ((real_add:real->real->real)
                                       ((real_sub:real->real->real)
                                        ((real_mul:real->real->real)
                                         ((real_of_num:num->real)2)
                                        (u:real))
                                       ((real_mul:real->real->real)
                                        ((real_of_num:num->real)3)
                                       (v:real)))
                                      ((real_mul:real->real->real)
                                       ((real_sub:real->real->real)
                                        ((real_mul:real->real->real)
                                         ((real_of_num:num->real)2)
                                        (v:real))
                                       (u:real))
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)3))))
                                      ((real_of_num:num->real)(q:num)) [67]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POS]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,63,62,66;
                                  (real_mul:real->real->real)
                                  ((real_add:real->real->real) (u:real)
                                  ((real_mul:real->real->real) (v:real)
                                  ((sqrt:real->real)
                                  ((real_of_num:num->real)3))))
                                  ((real_of_num:num->real)(q:num)) =
                                  (real_mul:real->real->real)
                                  ((real_add:real->real->real)
                                   ((real_of_num:num->real)2)
                                  ((sqrt:real->real)
                                  ((real_of_num:num->real)3)))
                                  (x:real)
                                  ==> (x:real) =
                                      (real_mul:real->real->real)
                                      ((real_add:real->real->real)
                                       ((real_sub:real->real->real)
                                        ((real_mul:real->real->real)
                                         ((real_of_num:num->real)2)
                                        (u:real))
                                       ((real_mul:real->real->real)
                                        ((real_of_num:num->real)3)
                                       (v:real)))
                                      ((real_mul:real->real->real)
                                       ((real_sub:real->real->real)
                                        ((real_mul:real->real->real)
                                         ((real_of_num:num->real)2)
                                        (v:real))
                                       (u:real))
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)3))))
                                      ((real_of_num:num->real)(q:num)) [68]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "&3") SQRT_POW_2)),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,63,62,67;
                                  (x:real) =
                                  (real_mul:real->real->real)
                                  ((real_add:real->real->real)
                                   ((real_sub:real->real->real)
                                    ((real_mul:real->real->real)
                                     ((real_of_num:num->real)2)
                                    (u:real))
                                   ((real_mul:real->real->real)
                                    ((real_of_num:num->real)3)
                                   (v:real)))
                                  ((real_mul:real->real->real)
                                   ((real_sub:real->real->real)
                                    ((real_mul:real->real->real)
                                     ((real_of_num:num->real)2)
                                    (v:real))
                                   (u:real))
                                  ((sqrt:real->real)
                                  ((real_of_num:num->real)3))))
                                  ((real_of_num:num->real)(q:num)) [69]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC SYM)),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,63,62,65,68;
                                  (integer:real->bool)
                                  ((real_sub:real->real->real)
                                   ((real_mul:real->real->real)
                                    ((real_of_num:num->real)2)
                                   (u:real))
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)3)
                                  (v:real))) /\
                                  (integer:real->bool)
                                  ((real_sub:real->real->real)
                                   ((real_mul:real->real->real)
                                    ((real_of_num:num->real)2)
                                   (v:real))
                                  (u:real)) /\
                                  (x:real) =
                                  (real_mul:real->real->real)
                                  ((real_add:real->real->real)
                                   ((real_sub:real->real->real)
                                    ((real_mul:real->real->real)
                                     ((real_of_num:num->real)2)
                                    (u:real))
                                   ((real_mul:real->real->real)
                                    ((real_of_num:num->real)3)
                                   (v:real)))
                                  ((real_mul:real->real->real)
                                   ((real_sub:real->real->real)
                                    ((real_mul:real->real->real)
                                     ((real_of_num:num->real)2)
                                    (v:real))
                                   (u:real))
                                  ((sqrt:real->real)
                                  ((real_of_num:num->real)3))))
                                  ((real_of_num:num->real)(q:num)) [70]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INTEGER_CLOSED]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,63,62,65,69;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "&2 * u - &3 * v"; parse_term "&2 * v - u"]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,63,62,65,70;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,63,62,64;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,61;
                            !(a:real) (b:real).
                                (integer:real->bool) (a:real) /\
                                (integer:real->bool) (b:real) /\
                                (real_mul:real->real->real)
                                ((real_add:real->real->real)
                                 ((real_of_num:num->real)2)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3)))
                                (x:real) =
                                (real_mul:real->real->real)
                                ((real_add:real->real->real) (a:real)
                                ((real_mul:real->real->real) (b:real)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3))))
                                ((real_of_num:num->real)(q:num))
                                ==> (?(a:real) (b:real).
                                         (integer:real->bool) (a:real) /\
                                         (integer:real->bool) (b:real) /\
                                         (x:real) =
                                         (real_mul:real->real->real)
                                         ((real_add:real->real->real)
                                          (a:real)
                                         ((real_mul:real->real->real)
                                          (b:real)
                                         ((sqrt:real->real)
                                         ((real_of_num:num->real)3))))
                                         ((real_of_num:num->real)
                                         (q:num))) [71]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "u:real"; parse_term "v:real"]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,60;
                            (?(a:real) (b:real).
                                 (integer:real->bool) (a:real) /\
                                 (integer:real->bool) (b:real) /\
                                 (real_mul:real->real->real)
                                 ((real_add:real->real->real)
                                  ((real_of_num:num->real)2)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3)))
                                 (x:real) =
                                 (real_mul:real->real->real)
                                 ((real_add:real->real->real) (a:real)
                                 ((real_mul:real->real->real) (b:real)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3))))
                                 ((real_of_num:num->real)(q:num)))
                            ==> (?(a:real) (b:real).
                                     (integer:real->bool) (a:real) /\
                                     (integer:real->bool) (b:real) /\
                                     (x:real) =
                                     (real_mul:real->real->real)
                                     ((real_add:real->real->real)
                                      (a:real)
                                     ((real_mul:real->real->real)
                                      (b:real)
                                     ((sqrt:real->real)
                                     ((real_of_num:num->real)3))))
                                     ((real_of_num:num->real)(q:num))) [72]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,71;
                            !(u:real) (v:real).
                                (integer:real->bool) (u:real) /\
                                (integer:real->bool) (v:real) /\
                                (x:real) =
                                (real_mul:real->real->real)
                                ((real_add:real->real->real) (u:real)
                                ((real_mul:real->real->real) (v:real)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3))))
                                ((real_of_num:num->real)(q:num))
                                ==> (?(a:real) (b:real).
                                         (integer:real->bool) (a:real) /\
                                         (integer:real->bool) (b:real) /\
                                         (real_mul:real->real->real)
                                         ((real_add:real->real->real)
                                          ((real_of_num:num->real)2)
                                         ((sqrt:real->real)
                                         ((real_of_num:num->real)3)))
                                         (x:real) =
                                         (real_mul:real->real->real)
                                         ((real_add:real->real->real)
                                          (a:real)
                                         ((real_mul:real->real->real)
                                          (b:real)
                                         ((sqrt:real->real)
                                         ((real_of_num:num->real)3))))
                                         ((real_of_num:num->real)
                                         (q:num))) [73]
                            proof
                              let u v be real;
                              (integer:real->bool) (v:real)
                              ==> (integer:real->bool) (u:real)
                              ==> (x:real) =
                                  (real_mul:real->real->real)
                                  ((real_add:real->real->real) (u:real)
                                  ((real_mul:real->real->real) (v:real)
                                  ((sqrt:real->real)
                                  ((real_of_num:num->real)3))))
                                  ((real_of_num:num->real)(q:num))
                              ==> (?(a:real) (b:real).
                                       (integer:real->bool) (a:real) /\
                                       (integer:real->bool) (b:real) /\
                                       (real_mul:real->real->real)
                                       ((real_add:real->real->real)
                                        ((real_of_num:num->real)2)
                                       ((sqrt:real->real)
                                       ((real_of_num:num->real)3)))
                                       (x:real) =
                                       (real_mul:real->real->real)
                                       ((real_add:real->real->real)
                                        (a:real)
                                       ((real_mul:real->real->real)
                                        (b:real)
                                       ((sqrt:real->real)
                                       ((real_of_num:num->real)3))))
                                       ((real_of_num:num->real)(q:num))) [74]
                              proof
                                assume (integer:real->bool) (v:real) [75];
                                assume (integer:real->bool) (u:real) [76];
                                (x:real) =
                                (real_mul:real->real->real)
                                ((real_add:real->real->real) (u:real)
                                ((real_mul:real->real->real) (v:real)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3))))
                                ((real_of_num:num->real)(q:num))
                                ==> (?(a:real) (b:real).
                                         (integer:real->bool) (a:real) /\
                                         (integer:real->bool) (b:real) /\
                                         (real_mul:real->real->real)
                                         ((real_add:real->real->real)
                                          ((real_of_num:num->real)2)
                                         ((sqrt:real->real)
                                         ((real_of_num:num->real)3)))
                                         (x:real) =
                                         (real_mul:real->real->real)
                                         ((real_add:real->real->real)
                                          (a:real)
                                         ((real_mul:real->real->real)
                                          (b:real)
                                         ((sqrt:real->real)
                                         ((real_of_num:num->real)3))))
                                         ((real_of_num:num->real)
                                         (q:num))) [77]
                                proof
                                  assume (x:real) =
                                         (real_mul:real->real->real)
                                         ((real_add:real->real->real)
                                          (u:real)
                                         ((real_mul:real->real->real)
                                          (v:real)
                                         ((sqrt:real->real)
                                         ((real_of_num:num->real)3))))
                                         ((real_of_num:num->real)
                                         (q:num)) [78];
                                  (real_pow:real->num->real)
                                  ((sqrt:real->real)
                                  ((real_of_num:num->real)3))
                                  2 =
                                  (real_of_num:num->real)3
                                  ==> (real_mul:real->real->real)
                                      ((real_add:real->real->real)
                                       (u:real)
                                      ((real_mul:real->real->real)
                                       (v:real)
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)3))))
                                      ((real_of_num:num->real)(q:num)) =
                                      (x:real)
                                  ==> (real_mul:real->real->real)
                                      ((real_add:real->real->real)
                                       ((real_of_num:num->real)2)
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)3)))
                                      ((real_mul:real->real->real)
                                       ((real_add:real->real->real)
                                        (u:real)
                                       ((real_mul:real->real->real)
                                        (v:real)
                                       ((sqrt:real->real)
                                       ((real_of_num:num->real)3))))
                                      ((real_of_num:num->real)(q:num))) =
                                      (real_mul:real->real->real)
                                      ((real_add:real->real->real)
                                       ((real_add:real->real->real)
                                        ((real_mul:real->real->real)
                                         ((real_of_num:num->real)2)
                                        (u:real))
                                       ((real_mul:real->real->real)
                                        ((real_of_num:num->real)3)
                                       (v:real)))
                                      ((real_mul:real->real->real)
                                       ((real_add:real->real->real)
                                        ((real_mul:real->real->real)
                                         ((real_of_num:num->real)2)
                                        (v:real))
                                       (u:real))
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)3))))
                                      ((real_of_num:num->real)(q:num)) [79]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC REAL_RING),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,76,75;
                                  ((real_le:real->real->bool)
                                   ((real_of_num:num->real)0)
                                   ((real_of_num:num->real)3)
                                   ==> (real_pow:real->num->real)
                                       ((sqrt:real->real)
                                       ((real_of_num:num->real)3))
                                       2 =
                                       (real_of_num:num->real)3)
                                  ==> (real_mul:real->real->real)
                                      ((real_add:real->real->real)
                                       (u:real)
                                      ((real_mul:real->real->real)
                                       (v:real)
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)3))))
                                      ((real_of_num:num->real)(q:num)) =
                                      (x:real)
                                  ==> (real_mul:real->real->real)
                                      ((real_add:real->real->real)
                                       ((real_of_num:num->real)2)
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)3)))
                                      ((real_mul:real->real->real)
                                       ((real_add:real->real->real)
                                        (u:real)
                                       ((real_mul:real->real->real)
                                        (v:real)
                                       ((sqrt:real->real)
                                       ((real_of_num:num->real)3))))
                                      ((real_of_num:num->real)(q:num))) =
                                      (real_mul:real->real->real)
                                      ((real_add:real->real->real)
                                       ((real_add:real->real->real)
                                        ((real_mul:real->real->real)
                                         ((real_of_num:num->real)2)
                                        (u:real))
                                       ((real_mul:real->real->real)
                                        ((real_of_num:num->real)3)
                                       (v:real)))
                                      ((real_mul:real->real->real)
                                       ((real_add:real->real->real)
                                        ((real_mul:real->real->real)
                                         ((real_of_num:num->real)2)
                                        (v:real))
                                       (u:real))
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)3))))
                                      ((real_of_num:num->real)(q:num)) [80]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POS]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,76,75,79;
                                  (real_mul:real->real->real)
                                  ((real_add:real->real->real) (u:real)
                                  ((real_mul:real->real->real) (v:real)
                                  ((sqrt:real->real)
                                  ((real_of_num:num->real)3))))
                                  ((real_of_num:num->real)(q:num)) =
                                  (x:real)
                                  ==> (real_mul:real->real->real)
                                      ((real_add:real->real->real)
                                       ((real_of_num:num->real)2)
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)3)))
                                      ((real_mul:real->real->real)
                                       ((real_add:real->real->real)
                                        (u:real)
                                       ((real_mul:real->real->real)
                                        (v:real)
                                       ((sqrt:real->real)
                                       ((real_of_num:num->real)3))))
                                      ((real_of_num:num->real)(q:num))) =
                                      (real_mul:real->real->real)
                                      ((real_add:real->real->real)
                                       ((real_add:real->real->real)
                                        ((real_mul:real->real->real)
                                         ((real_of_num:num->real)2)
                                        (u:real))
                                       ((real_mul:real->real->real)
                                        ((real_of_num:num->real)3)
                                       (v:real)))
                                      ((real_mul:real->real->real)
                                       ((real_add:real->real->real)
                                        ((real_mul:real->real->real)
                                         ((real_of_num:num->real)2)
                                        (v:real))
                                       (u:real))
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)3))))
                                      ((real_of_num:num->real)(q:num)) [81]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "&3") SQRT_POW_2)),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,76,75,80;
                                  (real_mul:real->real->real)
                                  ((real_add:real->real->real)
                                   ((real_of_num:num->real)2)
                                  ((sqrt:real->real)
                                  ((real_of_num:num->real)3)))
                                  ((real_mul:real->real->real)
                                   ((real_add:real->real->real)
                                    (u:real)
                                   ((real_mul:real->real->real)
                                    (v:real)
                                   ((sqrt:real->real)
                                   ((real_of_num:num->real)3))))
                                  ((real_of_num:num->real)(q:num))) =
                                  (real_mul:real->real->real)
                                  ((real_add:real->real->real)
                                   ((real_add:real->real->real)
                                    ((real_mul:real->real->real)
                                     ((real_of_num:num->real)2)
                                    (u:real))
                                   ((real_mul:real->real->real)
                                    ((real_of_num:num->real)3)
                                   (v:real)))
                                  ((real_mul:real->real->real)
                                   ((real_add:real->real->real)
                                    ((real_mul:real->real->real)
                                     ((real_of_num:num->real)2)
                                    (v:real))
                                   (u:real))
                                  ((sqrt:real->real)
                                  ((real_of_num:num->real)3))))
                                  ((real_of_num:num->real)(q:num)) [82]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC SYM)),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,76,75,78,81;
                                  (integer:real->bool)
                                  ((real_add:real->real->real)
                                   ((real_mul:real->real->real)
                                    ((real_of_num:num->real)2)
                                   (u:real))
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)3)
                                  (v:real))) /\
                                  (integer:real->bool)
                                  ((real_add:real->real->real)
                                   ((real_mul:real->real->real)
                                    ((real_of_num:num->real)2)
                                   (v:real))
                                  (u:real)) /\
                                  (real_mul:real->real->real)
                                  ((real_add:real->real->real)
                                   ((real_of_num:num->real)2)
                                  ((sqrt:real->real)
                                  ((real_of_num:num->real)3)))
                                  (x:real) =
                                  (real_mul:real->real->real)
                                  ((real_add:real->real->real)
                                   ((real_add:real->real->real)
                                    ((real_mul:real->real->real)
                                     ((real_of_num:num->real)2)
                                    (u:real))
                                   ((real_mul:real->real->real)
                                    ((real_of_num:num->real)3)
                                   (v:real)))
                                  ((real_mul:real->real->real)
                                   ((real_add:real->real->real)
                                    ((real_mul:real->real->real)
                                     ((real_of_num:num->real)2)
                                    (v:real))
                                   (u:real))
                                  ((sqrt:real->real)
                                  ((real_of_num:num->real)3))))
                                  ((real_of_num:num->real)(q:num)) [83]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [INTEGER_CLOSED]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,76,75,78,82;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "&2 * u + &3 * v"; parse_term "&2 * v + u"]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,76,75,78,83;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,76,75,77;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,74;
                            !(a:real) (b:real).
                                (integer:real->bool) (a:real) /\
                                (integer:real->bool) (b:real) /\
                                (x:real) =
                                (real_mul:real->real->real)
                                ((real_add:real->real->real) (a:real)
                                ((real_mul:real->real->real) (b:real)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3))))
                                ((real_of_num:num->real)(q:num))
                                ==> (?(a:real) (b:real).
                                         (integer:real->bool) (a:real) /\
                                         (integer:real->bool) (b:real) /\
                                         (real_mul:real->real->real)
                                         ((real_add:real->real->real)
                                          ((real_of_num:num->real)2)
                                         ((sqrt:real->real)
                                         ((real_of_num:num->real)3)))
                                         (x:real) =
                                         (real_mul:real->real->real)
                                         ((real_add:real->real->real)
                                          (a:real)
                                         ((real_mul:real->real->real)
                                          (b:real)
                                         ((sqrt:real->real)
                                         ((real_of_num:num->real)3))))
                                         ((real_of_num:num->real)
                                         (q:num))) [84]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "u:real"; parse_term "v:real"]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,73;
                            (?(a:real) (b:real).
                                 (integer:real->bool) (a:real) /\
                                 (integer:real->bool) (b:real) /\
                                 (x:real) =
                                 (real_mul:real->real->real)
                                 ((real_add:real->real->real) (a:real)
                                 ((real_mul:real->real->real) (b:real)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3))))
                                 ((real_of_num:num->real)(q:num)))
                            ==> (?(a:real) (b:real).
                                     (integer:real->bool) (a:real) /\
                                     (integer:real->bool) (b:real) /\
                                     (real_mul:real->real->real)
                                     ((real_add:real->real->real)
                                      ((real_of_num:num->real)2)
                                     ((sqrt:real->real)
                                     ((real_of_num:num->real)3)))
                                     (x:real) =
                                     (real_mul:real->real->real)
                                     ((real_add:real->real->real)
                                      (a:real)
                                     ((real_mul:real->real->real)
                                      (b:real)
                                     ((sqrt:real->real)
                                     ((real_of_num:num->real)3))))
                                     ((real_of_num:num->real)(q:num))) [85]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,84;
                            (?(a:real) (b:real).
                                 (integer:real->bool) (a:real) /\
                                 (integer:real->bool) (b:real) /\
                                 (real_mul:real->real->real)
                                 ((real_add:real->real->real)
                                  ((real_of_num:num->real)2)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3)))
                                 (x:real) =
                                 (real_mul:real->real->real)
                                 ((real_add:real->real->real) (a:real)
                                 ((real_mul:real->real->real) (b:real)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3))))
                                 ((real_of_num:num->real)(q:num))) =
                            (?(a:real) (b:real).
                                 (integer:real->bool) (a:real) /\
                                 (integer:real->bool) (b:real) /\
                                 (x:real) =
                                 (real_mul:real->real->real)
                                 ((real_add:real->real->real) (a:real)
                                 ((real_mul:real->real->real) (b:real)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3))))
                                 ((real_of_num:num->real)(q:num))) [86]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (EQ_TAC),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,72,85;
                            (?(a:real) (b:real).
                                 (integer:real->bool) (a:real) /\
                                 (integer:real->bool) (b:real) /\
                                 (real_sub:real->real->real)
                                 ((real_mul:real->real->real)
                                  ((real_add:real->real->real)
                                   ((real_of_num:num->real)2)
                                  ((sqrt:real->real)
                                  ((real_of_num:num->real)3)))
                                 (x:real))
                                 ((real_of_num:num->real)0) =
                                 (real_mul:real->real->real)
                                 ((real_add:real->real->real) (a:real)
                                 ((real_mul:real->real->real) (b:real)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3))))
                                 ((real_of_num:num->real)(q:num))) =
                            (?(a:real) (b:real).
                                 (integer:real->bool) (a:real) /\
                                 (integer:real->bool) (b:real) /\
                                 (real_sub:real->real->real) (x:real)
                                 ((real_of_num:num->real)0) =
                                 (real_mul:real->real->real)
                                 ((real_add:real->real->real) (a:real)
                                 ((real_mul:real->real->real) (b:real)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3))))
                                 ((real_of_num:num->real)(q:num))) [87]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_SUB_RZERO]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,86;
                            (equiv:real->real->bool)
                            ((real_mul:real->real->real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3)))
                            (x:real))
                            ((real_of_num:num->real)0) =
                            (equiv:real->real->bool) (x:real)
                            ((real_of_num:num->real)0) [88]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,87;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [cong]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,88;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "x - y:real"), (parse_term "x:real"))),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,59;
                        !(x:real) (y:real).
                            ((real_sub:real->real->real)
                             ((real_mul:real->real->real)
                              ((real_add:real->real->real)
                               ((real_of_num:num->real)2)
                              ((sqrt:real->real)
                              ((real_of_num:num->real)3)))
                             (x:real))
                             ((real_mul:real->real->real)
                              ((real_add:real->real->real)
                               ((real_of_num:num->real)2)
                              ((sqrt:real->real)
                              ((real_of_num:num->real)3)))
                             (y:real)) ==
                             (real_of_num:num->real)0)
                            (equiv:real->real->bool) =
                            ((real_sub:real->real->real) (x:real)
                             (y:real) ==
                             (real_of_num:num->real)0)
                            (equiv:real->real->bool) [89]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_SUB_LDISTRIB]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,58;
                        !(x:real) (y:real).
                            ((real_mul:real->real->real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3)))
                             (x:real) ==
                             (real_mul:real->real->real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3)))
                             (y:real))
                            (equiv:real->real->bool) =
                            ((x:real) == (y:real))
                            (equiv:real->real->bool) [90]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!x y:real. (x == y) equiv <=> (x - y == &0) equiv")
  (fun th -> ONCE_REWRITE_TAC [th])),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,57,89;
                        (!(x:real) (y:real).
                             ((real_mul:real->real->real)
                              ((real_add:real->real->real)
                               ((real_of_num:num->real)2)
                              ((sqrt:real->real)
                              ((real_of_num:num->real)3)))
                              (x:real) ==
                              (real_mul:real->real->real)
                              ((real_add:real->real->real)
                               ((real_of_num:num->real)2)
                              ((sqrt:real->real)
                              ((real_of_num:num->real)3)))
                              (y:real))
                             (equiv:real->real->bool) =
                             ((x:real) == (y:real))
                             (equiv:real->real->bool))
                        ==> (F:bool) [91]
                        proof
                          assume !(x:real) (y:real).
                                     ((real_mul:real->real->real)
                                      ((real_add:real->real->real)
                                       ((real_of_num:num->real)2)
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)3)))
                                      (x:real) ==
                                      (real_mul:real->real->real)
                                      ((real_add:real->real->real)
                                       ((real_of_num:num->real)2)
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)3)))
                                      (y:real))
                                     (equiv:real->real->bool) =
                                     ((x:real) == (y:real))
                                     (equiv:real->real->bool) [92];
                          !(r:num).
                              (real_mul:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_add:real->real->real)
                                ((real_of_num:num->real)2)
                               ((sqrt:real->real)
                               ((real_of_num:num->real)3)))
                              (2 EXP ((p:num) - 2)))
                              ((real_add:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_add:real->real->real)
                                 ((real_of_num:num->real)2)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3)))
                               (2 EXP ((p:num) - 2)))
                              ((real_pow:real->num->real)
                               ((real_sub:real->real->real)
                                ((real_of_num:num->real)2)
                               ((sqrt:real->real)
                               ((real_of_num:num->real)3)))
                              (2 EXP ((p:num) - 2)))) =
                              (real_mul:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_add:real->real->real)
                                ((real_of_num:num->real)2)
                               ((sqrt:real->real)
                               ((real_of_num:num->real)3)))
                              (2 EXP ((p:num) - 2)))
                              ((real_of_num:num->real)((r:num) *
                                                       (2 EXP (p:num) -
                                                        1)))
                              ==> ((real_pow:real->num->real)
                                   ((real_add:real->real->real)
                                    ((real_of_num:num->real)2)
                                   ((sqrt:real->real)
                                   ((real_of_num:num->real)3)))
                                   (2 EXP ((p:num) - 1)) ==
                                   (real_neg:real->real)
                                   ((real_of_num:num->real)1))
                                  (equiv:real->real->bool) [93]
                          proof
                            let r be num;
                            ?(a:num) (b:num).
                                (real_pow:real->num->real)
                                ((real_add:real->real->real)
                                 ((real_of_num:num->real)2)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3)))
                                (2 EXP ((p:num) - 2)) =
                                (real_add:real->real->real)
                                ((real_of_num:num->real)(a:num))
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)(b:num))
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3))) [94]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,9,12,11,16,15,14,18,20,22,29,40,54,92;
                            !(a:num) (b:num).
                                (real_pow:real->num->real)
                                ((real_add:real->real->real)
                                 ((real_of_num:num->real)2)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3)))
                                (2 EXP ((p:num) - 2)) =
                                (real_add:real->real->real)
                                ((real_of_num:num->real)(a:num))
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)(b:num))
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3)))
                                ==> (real_add:real->real->real)
                                    ((real_pow:real->num->real)
                                     ((real_add:real->real->real)
                                      ((real_of_num:num->real)2)
                                     ((sqrt:real->real)
                                     ((real_of_num:num->real)3)))
                                    (2 EXP ((p:num) - 1)))
                                    ((real_of_num:num->real)1) =
                                    (real_mul:real->real->real)
                                    ((real_pow:real->num->real)
                                     ((real_add:real->real->real)
                                      ((real_of_num:num->real)2)
                                     ((sqrt:real->real)
                                     ((real_of_num:num->real)3)))
                                    (2 EXP ((p:num) - 2)))
                                    ((real_of_num:num->real)((r:num) *
                                                             (2 EXP
                                                              (p:num) -
                                                              1)))
                                ==> ((real_pow:real->num->real)
                                     ((real_add:real->real->real)
                                      ((real_of_num:num->real)2)
                                     ((sqrt:real->real)
                                     ((real_of_num:num->real)3)))
                                     (2 EXP ((p:num) - 1)) ==
                                     (real_neg:real->real)
                                     ((real_of_num:num->real)1))
                                    (equiv:real->real->bool) [95]
                            proof
                              let a b be num;
                              assume (real_pow:real->num->real)
                                     ((real_add:real->real->real)
                                      ((real_of_num:num->real)2)
                                     ((sqrt:real->real)
                                     ((real_of_num:num->real)3)))
                                     (2 EXP ((p:num) - 2)) =
                                     (real_add:real->real->real)
                                     ((real_of_num:num->real)(a:num))
                                     ((real_mul:real->real->real)
                                      ((real_of_num:num->real)(b:num))
                                     ((sqrt:real->real)
                                     ((real_of_num:num->real)3))) [96];
                              !(s:num).
                                  ?(a':real) (b':real).
                                      (integer:real->bool) (a':real) /\
                                      (integer:real->bool) (b':real) /\
                                      (real_mul:real->real->real)
                                      ((real_add:real->real->real)
                                       ((real_of_num:num->real)(a:num))
                                      ((real_mul:real->real->real)
                                       ((real_of_num:num->real)(b:num))
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)3))))
                                      ((real_of_num:num->real)((r:num) *
                                                              (q:num) *
                                                              (s:num))) =
                                      (real_mul:real->real->real)
                                      ((real_add:real->real->real)
                                       (a':real)
                                      ((real_mul:real->real->real)
                                       (b':real)
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)3))))
                                      ((real_of_num:num->real)(q:num)) [97]
                              proof
                                let s be num;
                                (real_mul:real->real->real)
                                ((real_add:real->real->real)
                                 ((real_of_num:num->real)(a:num))
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)(b:num))
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3))))
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)(r:num))
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)(q:num))
                                ((real_of_num:num->real)(s:num)))) =
                                (real_mul:real->real->real)
                                ((real_add:real->real->real)
                                 ((real_mul:real->real->real)
                                  ((real_of_num:num->real)(a:num))
                                 ((real_mul:real->real->real)
                                  ((real_of_num:num->real)(r:num))
                                 ((real_of_num:num->real)(s:num))))
                                ((real_mul:real->real->real)
                                 ((real_mul:real->real->real)
                                  ((real_of_num:num->real)(b:num))
                                 ((real_mul:real->real->real)
                                  ((real_of_num:num->real)(r:num))
                                 ((real_of_num:num->real)(s:num))))
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3))))
                                ((real_of_num:num->real)(q:num)) [98]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,3,9,12,11,16,14,18,20,22,29,40,54,92,96;
                                (integer:real->bool)
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)(a:num))
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)(r:num))
                                ((real_of_num:num->real)(s:num)))) /\
                                (integer:real->bool)
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)(b:num))
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)(r:num))
                                ((real_of_num:num->real)(s:num)))) /\
                                (real_mul:real->real->real)
                                ((real_add:real->real->real)
                                 ((real_of_num:num->real)(a:num))
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)(b:num))
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3))))
                                ((real_of_num:num->real)((r:num) *
                                                         (q:num) *
                                                         (s:num))) =
                                (real_mul:real->real->real)
                                ((real_add:real->real->real)
                                 ((real_mul:real->real->real)
                                  ((real_of_num:num->real)(a:num))
                                 ((real_mul:real->real->real)
                                  ((real_of_num:num->real)(r:num))
                                 ((real_of_num:num->real)(s:num))))
                                ((real_mul:real->real->real)
                                 ((real_mul:real->real->real)
                                  ((real_of_num:num->real)(b:num))
                                 ((real_mul:real->real->real)
                                  ((real_of_num:num->real)(r:num))
                                 ((real_of_num:num->real)(s:num))))
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3))))
                                ((real_of_num:num->real)(q:num)) [99]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [INTEGER_CLOSED; GSYM REAL_OF_NUM_MUL]),4,3,9,12,11,16,14,18,20,22,29,40,54,92,96,98;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "&a * &r * &s"; parse_term "&b * &r * &s"]),4,3,9,12,11,16,14,18,20,22,29,40,54,92,96,99;
                              ?(a':real) (b':real).
                                  (integer:real->bool) (a':real) /\
                                  (integer:real->bool) (b':real) /\
                                  (real_mul:real->real->real)
                                  ((real_add:real->real->real)
                                   ((real_of_num:num->real)(a:num))
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)(b:num))
                                  ((sqrt:real->real)
                                  ((real_of_num:num->real)3))))
                                  ((real_of_num:num->real)((r:num) *
                                                           (2 EXP
                                                            (p:num) -
                                                            1))) =
                                  (real_mul:real->real->real)
                                  ((real_add:real->real->real)
                                   (a':real)
                                  ((real_mul:real->real->real)
                                   (b':real)
                                  ((sqrt:real->real)
                                  ((real_of_num:num->real)3))))
                                  ((real_of_num:num->real)(q:num)) [100]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "s:num") SUBST1_TAC)
     (REWRITE_RULE [divides]))),4,3,9,12,11,16,15,14,18,20,22,29,40,54,92,96,97;
                              ?(a:real) (b:real).
                                  (integer:real->bool) (a:real) /\
                                  (integer:real->bool) (b:real) /\
                                  (real_mul:real->real->real)
                                  ((real_pow:real->num->real)
                                   ((real_add:real->real->real)
                                    ((real_of_num:num->real)2)
                                   ((sqrt:real->real)
                                   ((real_of_num:num->real)3)))
                                  (2 EXP ((p:num) - 2)))
                                  ((real_of_num:num->real)((r:num) *
                                                           (2 EXP
                                                            (p:num) -
                                                            1))) =
                                  (real_mul:real->real->real)
                                  ((real_add:real->real->real) (a:real)
                                  ((real_mul:real->real->real) (b:real)
                                  ((sqrt:real->real)
                                  ((real_of_num:num->real)3))))
                                  ((real_of_num:num->real)(q:num)) [101]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,9,12,11,16,15,14,18,20,22,29,40,54,92,96,100;
                              (real_add:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_add:real->real->real)
                                ((real_of_num:num->real)2)
                               ((sqrt:real->real)
                               ((real_of_num:num->real)3)))
                              (2 EXP ((p:num) - 1)))
                              ((real_of_num:num->real)1) =
                              (real_mul:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_add:real->real->real)
                                ((real_of_num:num->real)2)
                               ((sqrt:real->real)
                               ((real_of_num:num->real)3)))
                              (2 EXP ((p:num) - 2)))
                              ((real_of_num:num->real)((r:num) *
                                                       (2 EXP (p:num) -
                                                        1)))
                              ==> (?(a:real) (b:real).
                                       (integer:real->bool) (a:real) /\
                                       (integer:real->bool) (b:real) /\
                                       (real_add:real->real->real)
                                       ((real_pow:real->num->real)
                                        ((real_add:real->real->real)
                                         ((real_of_num:num->real)2)
                                        ((sqrt:real->real)
                                        ((real_of_num:num->real)3)))
                                       (2 EXP ((p:num) - 1)))
                                       ((real_of_num:num->real)1) =
                                       (real_mul:real->real->real)
                                       ((real_add:real->real->real)
                                        (a:real)
                                       ((real_mul:real->real->real)
                                        (b:real)
                                       ((sqrt:real->real)
                                       ((real_of_num:num->real)3))))
                                       ((real_of_num:num->real)(q:num))) [102]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,3,9,12,11,16,15,14,18,20,22,29,40,54,92,96,101;
                              (real_add:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_add:real->real->real)
                                ((real_of_num:num->real)2)
                               ((sqrt:real->real)
                               ((real_of_num:num->real)3)))
                              (2 EXP ((p:num) - 1)))
                              ((real_of_num:num->real)1) =
                              (real_mul:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_add:real->real->real)
                                ((real_of_num:num->real)2)
                               ((sqrt:real->real)
                               ((real_of_num:num->real)3)))
                              (2 EXP ((p:num) - 2)))
                              ((real_of_num:num->real)((r:num) *
                                                       (2 EXP (p:num) -
                                                        1)))
                              ==> (?(a:real) (b:real).
                                       (integer:real->bool) (a:real) /\
                                       (integer:real->bool) (b:real) /\
                                       (real_sub:real->real->real)
                                       ((real_pow:real->num->real)
                                        ((real_add:real->real->real)
                                         ((real_of_num:num->real)2)
                                        ((sqrt:real->real)
                                        ((real_of_num:num->real)3)))
                                       (2 EXP ((p:num) - 1)))
                                       ((real_neg:real->real)
                                       ((real_of_num:num->real)1)) =
                                       (real_mul:real->real->real)
                                       ((real_add:real->real->real)
                                        (a:real)
                                       ((real_mul:real->real->real)
                                        (b:real)
                                       ((sqrt:real->real)
                                       ((real_of_num:num->real)3))))
                                       ((real_of_num:num->real)(q:num))) [103]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_SUB_RNEG]),4,3,9,12,11,16,15,14,18,20,22,29,40,54,92,96,102;
                              (real_add:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_add:real->real->real)
                                ((real_of_num:num->real)2)
                               ((sqrt:real->real)
                               ((real_of_num:num->real)3)))
                              (2 EXP ((p:num) - 1)))
                              ((real_of_num:num->real)1) =
                              (real_mul:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_add:real->real->real)
                                ((real_of_num:num->real)2)
                               ((sqrt:real->real)
                               ((real_of_num:num->real)3)))
                              (2 EXP ((p:num) - 2)))
                              ((real_of_num:num->real)((r:num) *
                                                       (2 EXP (p:num) -
                                                        1)))
                              ==> (equiv:real->real->bool)
                                  ((real_pow:real->num->real)
                                   ((real_add:real->real->real)
                                    ((real_of_num:num->real)2)
                                   ((sqrt:real->real)
                                   ((real_of_num:num->real)3)))
                                  (2 EXP ((p:num) - 1)))
                                  ((real_neg:real->real)
                                  ((real_of_num:num->real)1)) [104]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),4,3,9,12,11,16,15,14,18,20,22,29,40,54,92,96,103;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [cong]),4,3,9,12,11,16,15,14,18,20,22,29,40,54,92,96,104;
                            (real_add:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3)))
                            (2 EXP ((p:num) - 1)))
                            ((real_of_num:num->real)1) =
                            (real_mul:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3)))
                            (2 EXP ((p:num) - 2)))
                            ((real_of_num:num->real)((r:num) *
                                                     (2 EXP (p:num) -
                                                      1)))
                            ==> ((real_pow:real->num->real)
                                 ((real_add:real->real->real)
                                  ((real_of_num:num->real)2)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3)))
                                 (2 EXP ((p:num) - 1)) ==
                                 (real_neg:real->real)
                                 ((real_of_num:num->real)1))
                                (equiv:real->real->bool) [105] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?a b. (&2 + sqrt(&3)) pow (2 EXP (p - 2)) = &a + &b * sqrt(&3)")
  STRIP_ASSUME_TAC),4,3,9,12,11,16,15,14,18,20,22,29,40,54,92,94,95;
                            (real_add:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3)))
                            (2 EXP (SUC:num->num) ((p:num) - 2)))
                            ((real_of_num:num->real)1) =
                            (real_mul:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3)))
                            (2 EXP ((p:num) - 2)))
                            ((real_of_num:num->real)((r:num) *
                                                     (2 EXP (p:num) -
                                                      1)))
                            ==> ((real_pow:real->num->real)
                                 ((real_add:real->real->real)
                                  ((real_of_num:num->real)2)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3)))
                                 (2 EXP ((p:num) - 1)) ==
                                 (real_neg:real->real)
                                 ((real_of_num:num->real)1))
                                (equiv:real->real->bool) [106]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "2 <= p ==> SUC(p - 2) = p - 1")]),4,3,9,12,11,16,15,14,18,20,22,29,40,54,92,105;
                            (real_add:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3)))
                            (2 * 2 EXP ((p:num) - 2)))
                            ((real_of_num:num->real)1) =
                            (real_mul:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3)))
                            (2 EXP ((p:num) - 2)))
                            ((real_of_num:num->real)((r:num) *
                                                     (2 EXP (p:num) -
                                                      1)))
                            ==> ((real_pow:real->num->real)
                                 ((real_add:real->real->real)
                                  ((real_of_num:num->real)2)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3)))
                                 (2 EXP ((p:num) - 1)) ==
                                 (real_neg:real->real)
                                 ((real_of_num:num->real)1))
                                (equiv:real->real->bool) [107]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM (CONJUNCT2 EXP)]),4,3,9,12,11,16,15,14,18,20,22,29,40,54,92,106;
                            (real_add:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3)))
                            (2 * 2 EXP ((p:num) - 2)))
                            ((real_pow:real->num->real)
                             ((real_of_num:num->real)1)
                            (2 EXP ((p:num) - 2))) =
                            (real_mul:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3)))
                            (2 EXP ((p:num) - 2)))
                            ((real_of_num:num->real)((r:num) *
                                                     (2 EXP (p:num) -
                                                      1)))
                            ==> ((real_pow:real->num->real)
                                 ((real_add:real->real->real)
                                  ((real_of_num:num->real)2)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3)))
                                 (2 EXP ((p:num) - 1)) ==
                                 (real_neg:real->real)
                                 ((real_of_num:num->real)1))
                                (equiv:real->real->bool) [108]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_ONE]),4,3,9,12,11,16,15,14,18,20,22,29,40,54,92,107;
                            (real_add:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3)))
                            (2 * 2 EXP ((p:num) - 2)))
                            ((real_pow:real->num->real)
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)4)
                             ((real_of_num:num->real)3))
                            (2 EXP ((p:num) - 2))) =
                            (real_mul:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3)))
                            (2 EXP ((p:num) - 2)))
                            ((real_of_num:num->real)((r:num) *
                                                     (2 EXP (p:num) -
                                                      1)))
                            ==> ((real_pow:real->num->real)
                                 ((real_add:real->real->real)
                                  ((real_of_num:num->real)2)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3)))
                                 (2 EXP ((p:num) - 1)) ==
                                 (real_neg:real->real)
                                 ((real_of_num:num->real)1))
                                (equiv:real->real->bool) [109]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),4,3,9,12,11,16,15,14,18,20,22,29,40,54,92,108;
                            (real_add:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3)))
                            (2 * 2 EXP ((p:num) - 2)))
                            ((real_pow:real->num->real)
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)4)
                             ((real_pow:real->num->real)
                              ((sqrt:real->real)
                              ((real_of_num:num->real)3))
                             2))
                            (2 EXP ((p:num) - 2))) =
                            (real_mul:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3)))
                            (2 EXP ((p:num) - 2)))
                            ((real_of_num:num->real)((r:num) *
                                                     (2 EXP (p:num) -
                                                      1)))
                            ==> ((real_pow:real->num->real)
                                 ((real_add:real->real->real)
                                  ((real_of_num:num->real)2)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3)))
                                 (2 EXP ((p:num) - 1)) ==
                                 (real_neg:real->real)
                                 ((real_of_num:num->real)1))
                                (equiv:real->real->bool) [110]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_SQRT_POW_2; REAL_ABS_NUM]),4,3,9,12,11,16,15,14,18,20,22,29,40,54,92,109;
                            (real_add:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3)))
                            (2 * 2 EXP ((p:num) - 2)))
                            ((real_pow:real->num->real)
                             ((real_mul:real->real->real)
                              ((real_add:real->real->real)
                               ((real_of_num:num->real)2)
                              ((sqrt:real->real)
                              ((real_of_num:num->real)3)))
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3))))
                            (2 EXP ((p:num) - 2))) =
                            (real_mul:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3)))
                            (2 EXP ((p:num) - 2)))
                            ((real_of_num:num->real)((r:num) *
                                                     (2 EXP (p:num) -
                                                      1)))
                            ==> ((real_pow:real->num->real)
                                 ((real_add:real->real->real)
                                  ((real_of_num:num->real)2)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3)))
                                 (2 EXP ((p:num) - 1)) ==
                                 (real_neg:real->real)
                                 ((real_of_num:num->real)1))
                                (equiv:real->real->bool) [111]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "(&2 + s) * (&2 - s) = &4 - s pow 2")]),4,3,9,12,11,16,15,14,18,20,22,29,40,54,92,110;
                            (real_add:real->real->real)
                            ((real_mul:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_add:real->real->real)
                               ((real_of_num:num->real)2)
                              ((sqrt:real->real)
                              ((real_of_num:num->real)3)))
                             (2 EXP ((p:num) - 2)))
                            ((real_pow:real->num->real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3)))
                            (2 EXP ((p:num) - 2))))
                            ((real_mul:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_add:real->real->real)
                               ((real_of_num:num->real)2)
                              ((sqrt:real->real)
                              ((real_of_num:num->real)3)))
                             (2 EXP ((p:num) - 2)))
                            ((real_pow:real->num->real)
                             ((real_sub:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3)))
                            (2 EXP ((p:num) - 2)))) =
                            (real_mul:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3)))
                            (2 EXP ((p:num) - 2)))
                            ((real_of_num:num->real)((r:num) *
                                                     (2 EXP (p:num) -
                                                      1)))
                            ==> ((real_pow:real->num->real)
                                 ((real_add:real->real->real)
                                  ((real_of_num:num->real)2)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3)))
                                 (2 EXP ((p:num) - 1)) ==
                                 (real_neg:real->real)
                                 ((real_of_num:num->real)1))
                                (equiv:real->real->bool) [112]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_POW_MUL; GSYM REAL_POW_2; REAL_POW_POW]),4,3,9,12,11,16,15,14,18,20,22,29,40,54,92,111;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ADD_LDISTRIB]),4,3,9,12,11,16,15,14,18,20,22,29,40,54,92,112;
                          (?(q:num).
                               (real_add:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_add:real->real->real)
                                 ((real_of_num:num->real)2)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3)))
                               (2 EXP ((p:num) - 2)))
                               ((real_pow:real->num->real)
                                ((real_sub:real->real->real)
                                 ((real_of_num:num->real)2)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3)))
                               (2 EXP ((p:num) - 2))) =
                               (real_of_num:num->real)((q:num) *
                                                       (2 EXP (p:num) -
                                                        1)))
                          ==> ((real_pow:real->num->real)
                               ((real_add:real->real->real)
                                ((real_of_num:num->real)2)
                               ((sqrt:real->real)
                               ((real_of_num:num->real)3)))
                               (2 EXP ((p:num) - 1)) ==
                               (real_neg:real->real)
                               ((real_of_num:num->real)1))
                              (equiv:real->real->bool) [113]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "r:num")
     ((o) MP_TAC
        (AP_TERM (parse_term "(*) ((&2 + sqrt(&3)) pow (2 EXP (p - 2)))"))))),4,3,9,12,11,16,15,14,18,20,22,29,40,54,92,93;
                          (?(q:num) (x:num).
                               (x:num) = (q:num) * (2 EXP (p:num) - 1) /\
                               (real_add:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_add:real->real->real)
                                 ((real_of_num:num->real)2)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3)))
                               (2 EXP ((p:num) - 2)))
                               ((real_pow:real->num->real)
                                ((real_sub:real->real->real)
                                 ((real_of_num:num->real)2)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3)))
                               (2 EXP ((p:num) - 2))) =
                               (real_of_num:num->real)(x:num))
                          ==> ((real_pow:real->num->real)
                               ((real_add:real->real->real)
                                ((real_of_num:num->real)2)
                               ((sqrt:real->real)
                               ((real_of_num:num->real)3)))
                               (2 EXP ((p:num) - 1)) ==
                               (real_neg:real->real)
                               ((real_of_num:num->real)1))
                              (equiv:real->real->bool) [114]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM2]),4,3,9,12,11,16,15,14,18,20,22,29,40,54,92,113;
                          (?(x:num) (q:num).
                               (x:num) = (q:num) * (2 EXP (p:num) - 1) /\
                               (real_add:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_add:real->real->real)
                                 ((real_of_num:num->real)2)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3)))
                               (2 EXP ((p:num) - 2)))
                               ((real_pow:real->num->real)
                                ((real_sub:real->real->real)
                                 ((real_of_num:num->real)2)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3)))
                               (2 EXP ((p:num) - 2))) =
                               (real_of_num:num->real)(x:num))
                          ==> ((real_pow:real->num->real)
                               ((real_add:real->real->real)
                                ((real_of_num:num->real)2)
                               ((sqrt:real->real)
                               ((real_of_num:num->real)3)))
                               (2 EXP ((p:num) - 1)) ==
                               (real_neg:real->real)
                               ((real_of_num:num->real)1))
                              (equiv:real->real->bool) [115]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),4,3,9,12,11,16,15,14,18,20,22,29,40,54,92,114;
                          (?(x:num).
                               (x:num) MOD (2 EXP (p:num) - 1) = 0 /\
                               (real_add:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_add:real->real->real)
                                 ((real_of_num:num->real)2)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3)))
                               (2 EXP ((p:num) - 2)))
                               ((real_pow:real->num->real)
                                ((real_sub:real->real->real)
                                 ((real_of_num:num->real)2)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3)))
                               (2 EXP ((p:num) - 2))) =
                               (real_of_num:num->real)(x:num))
                          ==> ((real_pow:real->num->real)
                               ((real_add:real->real->real)
                                ((real_of_num:num->real)2)
                               ((sqrt:real->real)
                               ((real_of_num:num->real)3)))
                               (2 EXP ((p:num) - 1)) ==
                               (real_neg:real->real)
                               ((real_of_num:num->real)1))
                              (equiv:real->real->bool) [116]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [MOD_EQ_0; LEFT_AND_EXISTS_THM]),4,3,9,12,11,16,15,14,18,20,22,29,40,54,92,115;
                          (?(x:num).
                               0 = (x:num) MOD (2 EXP (p:num) - 1) /\
                               (real_of_num:num->real)(x:num) =
                               (real_add:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_add:real->real->real)
                                 ((real_of_num:num->real)2)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3)))
                               (2 EXP ((p:num) - 2)))
                               ((real_pow:real->num->real)
                                ((real_sub:real->real->real)
                                 ((real_of_num:num->real)2)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3)))
                               (2 EXP ((p:num) - 2))))
                          ==> ((real_pow:real->num->real)
                               ((real_add:real->real->real)
                                ((real_of_num:num->real)2)
                               ((sqrt:real->real)
                               ((real_of_num:num->real)3)))
                               (2 EXP ((p:num) - 1)) ==
                               (real_neg:real->real)
                               ((real_of_num:num->real)1))
                              (equiv:real->real->bool) [117]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [EQ_SYM_EQ]),4,3,9,12,11,16,15,14,18,20,22,29,40,54,92,116;
                          (~(2 EXP (p:num) - 1 = 0)
                           ==> (?(x:num).
                                    (llseq:num->num->num)
                                    (2 EXP (p:num) - 1)
                                    ((p:num) - 2) =
                                    (x:num) MOD (2 EXP (p:num) - 1) /\
                                    (real_of_num:num->real)(x:num) =
                                    (real_add:real->real->real)
                                    ((real_pow:real->num->real)
                                     ((real_add:real->real->real)
                                      ((real_of_num:num->real)2)
                                     ((sqrt:real->real)
                                     ((real_of_num:num->real)3)))
                                    (2 EXP ((p:num) - 2)))
                                    ((real_pow:real->num->real)
                                     ((real_sub:real->real->real)
                                      ((real_of_num:num->real)2)
                                     ((sqrt:real->real)
                                     ((real_of_num:num->real)3)))
                                    (2 EXP ((p:num) - 2)))))
                          ==> ((real_pow:real->num->real)
                               ((real_add:real->real->real)
                                ((real_of_num:num->real)2)
                               ((sqrt:real->real)
                               ((real_of_num:num->real)3)))
                               (2 EXP ((p:num) - 1)) ==
                               (real_neg:real->real)
                               ((real_of_num:num->real)1))
                              (equiv:real->real->bool) [118]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,9,12,11,16,15,14,18,20,22,29,40,54,92,117;
                          ((real_pow:real->num->real)
                           ((real_add:real->real->real)
                            ((real_of_num:num->real)2)
                           ((sqrt:real->real)
                           ((real_of_num:num->real)3)))
                           (2 EXP ((p:num) - 1)) ==
                           (real_neg:real->real)
                           ((real_of_num:num->real)1))
                          (equiv:real->real->bool) [119]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "2 EXP p - 1"; parse_term "p - 2"] LLSEQ_CLOSEDFORM)),4,3,9,12,11,16,15,14,18,20,22,29,40,54,92,118;
                          ((real_pow:real->num->real)
                           ((real_add:real->real->real)
                            ((real_of_num:num->real)2)
                           ((sqrt:real->real)
                           ((real_of_num:num->real)3)))
                           (2 EXP ((p:num) - 1)) ==
                           (real_neg:real->real)
                           ((real_of_num:num->real)1))
                          (equiv:real->real->bool)
                          ==> (F:bool) [120]
                          proof
                            assume ((real_pow:real->num->real)
                                    ((real_add:real->real->real)
                                     ((real_of_num:num->real)2)
                                    ((sqrt:real->real)
                                    ((real_of_num:num->real)3)))
                                    (2 EXP ((p:num) - 1)) ==
                                    (real_neg:real->real)
                                    ((real_of_num:num->real)1))
                                   (equiv:real->real->bool) [121];
                            !(a:real) (b:real).
                                (integer:real->bool) (a:real) /\
                                (integer:real->bool) (b:real) /\
                                (real_pow:real->num->real)
                                ((real_add:real->real->real)
                                 ((real_of_num:num->real)2)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3)))
                                (2 EXP ((p:num) - 1)) =
                                (real_sub:real->real->real)
                                ((real_mul:real->real->real)
                                 ((real_add:real->real->real) (a:real)
                                 ((real_mul:real->real->real) (b:real)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3))))
                                ((real_of_num:num->real)(q:num)))
                                ((real_of_num:num->real)1)
                                ==> (?(a:real) (b:real).
                                         (integer:real->bool) (a:real) /\
                                         (integer:real->bool) (b:real) /\
                                         (real_sub:real->real->real)
                                         ((real_pow:real->num->real)
                                          ((real_add:real->real->real)
                                           ((real_of_num:num->real)2)
                                          ((sqrt:real->real)
                                          ((real_of_num:num->real)3)))
                                         (2 EXP (p:num)))
                                         ((real_of_num:num->real)1) =
                                         (real_mul:real->real->real)
                                         ((real_add:real->real->real)
                                          (a:real)
                                         ((real_mul:real->real->real)
                                          (b:real)
                                         ((sqrt:real->real)
                                         ((real_of_num:num->real)3))))
                                         ((real_of_num:num->real)
                                         (q:num))) [122]
                            proof
                              let a b be real;
                              (real_pow:real->num->real)
                              ((real_add:real->real->real)
                               ((real_of_num:num->real)2)
                              ((sqrt:real->real)
                              ((real_of_num:num->real)3)))
                              (2 EXP ((p:num) - 1)) =
                              (real_sub:real->real->real)
                              ((real_mul:real->real->real)
                               ((real_add:real->real->real) (a:real)
                               ((real_mul:real->real->real) (b:real)
                               ((sqrt:real->real)
                               ((real_of_num:num->real)3))))
                              ((real_of_num:num->real)(q:num)))
                              ((real_of_num:num->real)1)
                              ==> (integer:real->bool) (b:real)
                              ==> (integer:real->bool) (a:real)
                              ==> (?(a:real) (b:real).
                                       (integer:real->bool) (a:real) /\
                                       (integer:real->bool) (b:real) /\
                                       (real_sub:real->real->real)
                                       ((real_pow:real->num->real)
                                        ((real_add:real->real->real)
                                         ((real_of_num:num->real)2)
                                        ((sqrt:real->real)
                                        ((real_of_num:num->real)3)))
                                       (2 EXP (p:num)))
                                       ((real_of_num:num->real)1) =
                                       (real_mul:real->real->real)
                                       ((real_add:real->real->real)
                                        (a:real)
                                       ((real_mul:real->real->real)
                                        (b:real)
                                       ((sqrt:real->real)
                                       ((real_of_num:num->real)3))))
                                       ((real_of_num:num->real)(q:num))) [123]
                              proof
                                assume (real_pow:real->num->real)
                                       ((real_add:real->real->real)
                                        ((real_of_num:num->real)2)
                                       ((sqrt:real->real)
                                       ((real_of_num:num->real)3)))
                                       (2 EXP ((p:num) - 1)) =
                                       (real_sub:real->real->real)
                                       ((real_mul:real->real->real)
                                        ((real_add:real->real->real)
                                         (a:real)
                                        ((real_mul:real->real->real)
                                         (b:real)
                                        ((sqrt:real->real)
                                        ((real_of_num:num->real)3))))
                                       ((real_of_num:num->real)(q:num)))
                                       ((real_of_num:num->real)1) [124];
                                assume (integer:real->bool) (b:real) [125];
                                assume (integer:real->bool) (a:real) [126];
                                2 <= (p:num)
                                ==> (p:num) = (p:num) - 1 + 1 [127]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,126,125,124;
                                (p:num) = (p:num) - 1 + 1 [128]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "2 <= p")),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,126,125,124,127;
                                (real_pow:real->num->real)
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3))
                                2 =
                                (real_of_num:num->real)3
                                ==> (real_sub:real->real->real)
                                    ((real_pow:real->num->real)
                                     ((real_sub:real->real->real)
                                      ((real_mul:real->real->real)
                                       ((real_add:real->real->real)
                                        (a:real)
                                       ((real_mul:real->real->real)
                                        (b:real)
                                       ((sqrt:real->real)
                                       ((real_of_num:num->real)3))))
                                      ((real_of_num:num->real)(q:num)))
                                     ((real_of_num:num->real)1))
                                    2)
                                    ((real_of_num:num->real)1) =
                                    (real_mul:real->real->real)
                                    ((real_add:real->real->real)
                                     ((real_sub:real->real->real)
                                      ((real_mul:real->real->real)
                                       ((real_of_num:num->real)(q:num))
                                      ((real_add:real->real->real)
                                       ((real_pow:real->num->real)
                                        (a:real)
                                       2)
                                      ((real_mul:real->real->real)
                                       ((real_of_num:num->real)3)
                                      ((real_pow:real->num->real)
                                       (b:real)
                                      2))))
                                     ((real_mul:real->real->real)
                                      ((real_of_num:num->real)2)
                                     (a:real)))
                                    ((real_mul:real->real->real)
                                     ((real_sub:real->real->real)
                                      ((real_mul:real->real->real)
                                       ((real_of_num:num->real)2)
                                      ((real_mul:real->real->real)
                                       (a:real)
                                      ((real_mul:real->real->real)
                                       (b:real)
                                      ((real_of_num:num->real)(q:num)))))
                                     ((real_mul:real->real->real)
                                      ((real_of_num:num->real)2)
                                     (b:real)))
                                    ((sqrt:real->real)
                                    ((real_of_num:num->real)3))))
                                    ((real_of_num:num->real)(q:num)) [129]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (CONV_TAC REAL_RING),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,126,125,124;
                                ((real_le:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((real_of_num:num->real)3)
                                 ==> (real_pow:real->num->real)
                                     ((sqrt:real->real)
                                     ((real_of_num:num->real)3))
                                     2 =
                                     (real_of_num:num->real)3)
                                ==> (real_sub:real->real->real)
                                    ((real_pow:real->num->real)
                                     ((real_sub:real->real->real)
                                      ((real_mul:real->real->real)
                                       ((real_add:real->real->real)
                                        (a:real)
                                       ((real_mul:real->real->real)
                                        (b:real)
                                       ((sqrt:real->real)
                                       ((real_of_num:num->real)3))))
                                      ((real_of_num:num->real)(q:num)))
                                     ((real_of_num:num->real)1))
                                    2)
                                    ((real_of_num:num->real)1) =
                                    (real_mul:real->real->real)
                                    ((real_add:real->real->real)
                                     ((real_sub:real->real->real)
                                      ((real_mul:real->real->real)
                                       ((real_of_num:num->real)(q:num))
                                      ((real_add:real->real->real)
                                       ((real_pow:real->num->real)
                                        (a:real)
                                       2)
                                      ((real_mul:real->real->real)
                                       ((real_of_num:num->real)3)
                                      ((real_pow:real->num->real)
                                       (b:real)
                                      2))))
                                     ((real_mul:real->real->real)
                                      ((real_of_num:num->real)2)
                                     (a:real)))
                                    ((real_mul:real->real->real)
                                     ((real_sub:real->real->real)
                                      ((real_mul:real->real->real)
                                       ((real_of_num:num->real)2)
                                      ((real_mul:real->real->real)
                                       (a:real)
                                      ((real_mul:real->real->real)
                                       (b:real)
                                      ((real_of_num:num->real)(q:num)))))
                                     ((real_mul:real->real->real)
                                      ((real_of_num:num->real)2)
                                     (b:real)))
                                    ((sqrt:real->real)
                                    ((real_of_num:num->real)3))))
                                    ((real_of_num:num->real)(q:num)) [130]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POS]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,126,125,124,129;
                                (real_sub:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_sub:real->real->real)
                                  ((real_mul:real->real->real)
                                   ((real_add:real->real->real)
                                    (a:real)
                                   ((real_mul:real->real->real)
                                    (b:real)
                                   ((sqrt:real->real)
                                   ((real_of_num:num->real)3))))
                                  ((real_of_num:num->real)(q:num)))
                                 ((real_of_num:num->real)1))
                                2)
                                ((real_of_num:num->real)1) =
                                (real_mul:real->real->real)
                                ((real_add:real->real->real)
                                 ((real_sub:real->real->real)
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)(q:num))
                                  ((real_add:real->real->real)
                                   ((real_pow:real->num->real) (a:real)
                                   2)
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)3)
                                  ((real_pow:real->num->real) (b:real)
                                  2))))
                                 ((real_mul:real->real->real)
                                  ((real_of_num:num->real)2)
                                 (a:real)))
                                ((real_mul:real->real->real)
                                 ((real_sub:real->real->real)
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)2)
                                  ((real_mul:real->real->real) (a:real)
                                  ((real_mul:real->real->real) (b:real)
                                  ((real_of_num:num->real)(q:num)))))
                                 ((real_mul:real->real->real)
                                  ((real_of_num:num->real)2)
                                 (b:real)))
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3))))
                                ((real_of_num:num->real)(q:num)) [131]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "&3") SQRT_POW_2)),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,126,125,124,130;
                                (real_sub:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_sub:real->real->real)
                                  ((real_mul:real->real->real)
                                   ((real_add:real->real->real)
                                    (a:real)
                                   ((real_mul:real->real->real)
                                    (b:real)
                                   ((sqrt:real->real)
                                   ((real_of_num:num->real)3))))
                                  ((real_of_num:num->real)(q:num)))
                                 ((real_of_num:num->real)1))
                                (2 EXP 1))
                                ((real_of_num:num->real)1) =
                                (real_mul:real->real->real)
                                ((real_add:real->real->real)
                                 ((real_sub:real->real->real)
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)(q:num))
                                  ((real_add:real->real->real)
                                   ((real_pow:real->num->real) (a:real)
                                   2)
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)3)
                                  ((real_pow:real->num->real) (b:real)
                                  2))))
                                 ((real_mul:real->real->real)
                                  ((real_of_num:num->real)2)
                                 (a:real)))
                                ((real_mul:real->real->real)
                                 ((real_sub:real->real->real)
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)2)
                                  ((real_mul:real->real->real) (a:real)
                                  ((real_mul:real->real->real) (b:real)
                                  ((real_of_num:num->real)(q:num)))))
                                 ((real_mul:real->real->real)
                                  ((real_of_num:num->real)2)
                                 (b:real)))
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3))))
                                ((real_of_num:num->real)(q:num)) [132]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,126,125,124,131;
                                (integer:real->bool)
                                ((real_sub:real->real->real)
                                 ((real_mul:real->real->real)
                                  ((real_of_num:num->real)(q:num))
                                 ((real_add:real->real->real)
                                  ((real_pow:real->num->real) (a:real)
                                  2)
                                 ((real_mul:real->real->real)
                                  ((real_of_num:num->real)3)
                                 ((real_pow:real->num->real) (b:real)
                                 2))))
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)2)
                                (a:real))) /\
                                (integer:real->bool)
                                ((real_sub:real->real->real)
                                 ((real_mul:real->real->real)
                                  ((real_of_num:num->real)2)
                                 ((real_mul:real->real->real) (a:real)
                                 ((real_mul:real->real->real) (b:real)
                                 ((real_of_num:num->real)(q:num)))))
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)2)
                                (b:real))) /\
                                (real_sub:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_sub:real->real->real)
                                  ((real_mul:real->real->real)
                                   ((real_add:real->real->real)
                                    (a:real)
                                   ((real_mul:real->real->real)
                                    (b:real)
                                   ((sqrt:real->real)
                                   ((real_of_num:num->real)3))))
                                  ((real_of_num:num->real)(q:num)))
                                 ((real_of_num:num->real)1))
                                (2 EXP 1))
                                ((real_of_num:num->real)1) =
                                (real_mul:real->real->real)
                                ((real_add:real->real->real)
                                 ((real_sub:real->real->real)
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)(q:num))
                                  ((real_add:real->real->real)
                                   ((real_pow:real->num->real) (a:real)
                                   2)
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)3)
                                  ((real_pow:real->num->real) (b:real)
                                  2))))
                                 ((real_mul:real->real->real)
                                  ((real_of_num:num->real)2)
                                 (a:real)))
                                ((real_mul:real->real->real)
                                 ((real_sub:real->real->real)
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)2)
                                  ((real_mul:real->real->real) (a:real)
                                  ((real_mul:real->real->real) (b:real)
                                  ((real_of_num:num->real)(q:num)))))
                                 ((real_mul:real->real->real)
                                  ((real_of_num:num->real)2)
                                 (b:real)))
                                ((sqrt:real->real)
                                ((real_of_num:num->real)3))))
                                ((real_of_num:num->real)(q:num)) [133]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (thenl_ CONJ_TAC [ASM_MESON_TAC [INTEGER_CLOSED]; ALL_TAC])),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,126,125,124,132;
                                ?(b':real).
                                    (integer:real->bool)
                                    ((real_sub:real->real->real)
                                     ((real_mul:real->real->real)
                                      ((real_of_num:num->real)(q:num))
                                     ((real_add:real->real->real)
                                      ((real_pow:real->num->real)
                                       (a:real)
                                      2)
                                     ((real_mul:real->real->real)
                                      ((real_of_num:num->real)3)
                                     ((real_pow:real->num->real)
                                      (b:real)
                                     2))))
                                    ((real_mul:real->real->real)
                                     ((real_of_num:num->real)2)
                                    (a:real))) /\
                                    (integer:real->bool) (b':real) /\
                                    (real_sub:real->real->real)
                                    ((real_pow:real->num->real)
                                     ((real_sub:real->real->real)
                                      ((real_mul:real->real->real)
                                       ((real_add:real->real->real)
                                        (a:real)
                                       ((real_mul:real->real->real)
                                        (b:real)
                                       ((sqrt:real->real)
                                       ((real_of_num:num->real)3))))
                                      ((real_of_num:num->real)(q:num)))
                                     ((real_of_num:num->real)1))
                                    (2 EXP 1))
                                    ((real_of_num:num->real)1) =
                                    (real_mul:real->real->real)
                                    ((real_add:real->real->real)
                                     ((real_sub:real->real->real)
                                      ((real_mul:real->real->real)
                                       ((real_of_num:num->real)(q:num))
                                      ((real_add:real->real->real)
                                       ((real_pow:real->num->real)
                                        (a:real)
                                       2)
                                      ((real_mul:real->real->real)
                                       ((real_of_num:num->real)3)
                                      ((real_pow:real->num->real)
                                       (b:real)
                                      2))))
                                     ((real_mul:real->real->real)
                                      ((real_of_num:num->real)2)
                                     (a:real)))
                                    ((real_mul:real->real->real)
                                     (b':real)
                                    ((sqrt:real->real)
                                    ((real_of_num:num->real)3))))
                                    ((real_of_num:num->real)(q:num)) [134]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&2 * a * b * &q - &2 * b")),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,126,125,124,133;
                                ?(a':real) (b':real).
                                    (integer:real->bool) (a':real) /\
                                    (integer:real->bool) (b':real) /\
                                    (real_sub:real->real->real)
                                    ((real_pow:real->num->real)
                                     ((real_sub:real->real->real)
                                      ((real_mul:real->real->real)
                                       ((real_add:real->real->real)
                                        (a:real)
                                       ((real_mul:real->real->real)
                                        (b:real)
                                       ((sqrt:real->real)
                                       ((real_of_num:num->real)3))))
                                      ((real_of_num:num->real)(q:num)))
                                     ((real_of_num:num->real)1))
                                    (2 EXP 1))
                                    ((real_of_num:num->real)1) =
                                    (real_mul:real->real->real)
                                    ((real_add:real->real->real)
                                     (a':real)
                                    ((real_mul:real->real->real)
                                     (b':real)
                                    ((sqrt:real->real)
                                    ((real_of_num:num->real)3))))
                                    ((real_of_num:num->real)(q:num)) [135]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&q * (a pow 2 + &3 * b pow 2) - &2 * a")),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,126,125,124,134;
                                ?(a:real) (b:real).
                                    (integer:real->bool) (a:real) /\
                                    (integer:real->bool) (b:real) /\
                                    (real_sub:real->real->real)
                                    ((real_pow:real->num->real)
                                     ((real_add:real->real->real)
                                      ((real_of_num:num->real)2)
                                     ((sqrt:real->real)
                                     ((real_of_num:num->real)3)))
                                    (2 EXP ((p:num) - 1 + 1)))
                                    ((real_of_num:num->real)1) =
                                    (real_mul:real->real->real)
                                    ((real_add:real->real->real)
                                     (a:real)
                                    ((real_mul:real->real->real)
                                     (b:real)
                                    ((sqrt:real->real)
                                    ((real_of_num:num->real)3))))
                                    ((real_of_num:num->real)(q:num)) [136]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [EXP_ADD; GSYM REAL_POW_POW]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,126,125,124,135;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p = (p - 1) + 1") SUBST1_TAC),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,126,125,124,128,136;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,123;
                            (?(a:real) (b:real).
                                 (integer:real->bool) (a:real) /\
                                 (integer:real->bool) (b:real) /\
                                 (real_sub:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_add:real->real->real)
                                   ((real_of_num:num->real)2)
                                  ((sqrt:real->real)
                                  ((real_of_num:num->real)3)))
                                 (2 EXP ((p:num) - 1)))
                                 ((real_neg:real->real)
                                 ((real_of_num:num->real)1)) =
                                 (real_mul:real->real->real)
                                 ((real_add:real->real->real) (a:real)
                                 ((real_mul:real->real->real) (b:real)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3))))
                                 ((real_of_num:num->real)(q:num)))
                            ==> (?(a:real) (b:real).
                                     (integer:real->bool) (a:real) /\
                                     (integer:real->bool) (b:real) /\
                                     (real_sub:real->real->real)
                                     ((real_pow:real->num->real)
                                      ((real_add:real->real->real)
                                       ((real_of_num:num->real)2)
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)3)))
                                     (2 EXP (p:num)))
                                     ((real_of_num:num->real)1) =
                                     (real_mul:real->real->real)
                                     ((real_add:real->real->real)
                                      (a:real)
                                     ((real_mul:real->real->real)
                                      (b:real)
                                     ((sqrt:real->real)
                                     ((real_of_num:num->real)3))))
                                     ((real_of_num:num->real)(q:num))) [137]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [LEFT_IMP_EXISTS_THM;
  REAL_ARITH (parse_term "a - -- &1  = b <=> a = b - &1")]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,122;
                            (equiv:real->real->bool)
                            ((real_pow:real->num->real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3)))
                            (2 EXP ((p:num) - 1)))
                            ((real_neg:real->real)
                            ((real_of_num:num->real)1))
                            ==> (equiv:real->real->bool)
                                ((real_pow:real->num->real)
                                 ((real_add:real->real->real)
                                  ((real_of_num:num->real)2)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3)))
                                (2 EXP (p:num)))
                                ((real_of_num:num->real)1) [138]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,137;
                            (equiv:real->real->bool)
                            ((real_pow:real->num->real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3)))
                            (2 EXP ((p:num) - 1)))
                            ((real_neg:real->real)
                            ((real_of_num:num->real)1))
                            ==> ((real_pow:real->num->real)
                                 ((real_add:real->real->real)
                                  ((real_of_num:num->real)2)
                                 ((sqrt:real->real)
                                 ((real_of_num:num->real)3)))
                                 (2 EXP (p:num)) ==
                                 (real_of_num:num->real)1)
                                (equiv:real->real->bool) [139]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [cong]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,138;
                            ((real_pow:real->num->real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3)))
                             (2 EXP (p:num)) ==
                             (real_of_num:num->real)1)
                            (equiv:real->real->bool) [140]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [cong]))),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,139;
                            ((real_pow:real->num->real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)2)
                             ((sqrt:real->real)
                             ((real_of_num:num->real)3)))
                             (2 EXP (p:num)) ==
                             (real_of_num:num->real)1)
                            (equiv:real->real->bool)
                            ==> (F:bool) [141]
                            proof
                              assume ((real_pow:real->num->real)
                                      ((real_add:real->real->real)
                                       ((real_of_num:num->real)2)
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)3)))
                                      (2 EXP (p:num)) ==
                                      (real_of_num:num->real)1)
                                     (equiv:real->real->bool) [142];
                              !(n:num).
                                  ?(p1:num) (p2:num).
                                      (\(y:real).
                                           ((y:real) ==
                                            (ITER:num->(real->real)->real->real)
                                            (n:num)
                                            (\(y:real).
                                                 (real_mul:real->real->real)
                                                 ((real_add:real->real->real)
                                                  ((real_of_num:num->real)2)
                                                 ((sqrt:real->real)
                                                 ((real_of_num:num->real)3)))
                                                 (y:real))
                                            ((real_of_num:num->real)1))
                                           (equiv:real->real->bool)) =
                                      (\(y:real).
                                           ((y:real) ==
                                            (real_add:real->real->real)
                                            ((real_of_num:num->real)
                                            (p1:num))
                                            ((real_mul:real->real->real)
                                             ((real_of_num:num->real)
                                             (p2:num))
                                            ((sqrt:real->real)
                                            ((real_of_num:num->real)3))))
                                           (equiv:real->real->bool)) /\
                                      (p1:num),(p2:num) IN
                                      (0..(q:num) - 1) CROSS
                                      (0..(q:num) - 1) [143]
                              proof
                                let n be num;
                                !(a:num).
                                    (?(b:num).
                                         (real_pow:real->num->real)
                                         ((real_add:real->real->real)
                                          ((real_of_num:num->real)2)
                                         ((sqrt:real->real)
                                         ((real_of_num:num->real)3)))
                                         (n:num) =
                                         (real_add:real->real->real)
                                         ((real_of_num:num->real)
                                         (a:num))
                                         ((real_mul:real->real->real)
                                          ((real_of_num:num->real)
                                          (b:num))
                                         ((sqrt:real->real)
                                         ((real_of_num:num->real)3))))
                                    ==> (?(p1:num) (p2:num).
                                             (\(y:real).
                                                  ((y:real) ==
                                                   (real_pow:real->num->real)
                                                   ((real_add:real->real->real)
                                                    ((real_of_num:num->real)2)
                                                   ((sqrt:real->real)
                                                   ((real_of_num:num->real)3)))
                                                   (n:num))
                                                  (equiv:real->real->bool)) =
                                             (\(y:real).
                                                  ((y:real) ==
                                                   (real_add:real->real->real)
                                                   ((real_of_num:num->real)
                                                   (p1:num))
                                                   ((real_mul:real->real->real)
                                                    ((real_of_num:num->real)
                                                    (p2:num))
                                                   ((sqrt:real->real)
                                                   ((real_of_num:num->real)3))))
                                                  (equiv:real->real->bool)) /\
                                             (p1:num) IN 0..(q:num) - 1 /\
                                             (p2:num) IN 0..(q:num) - 1) [144]
                                proof
                                  let a be num;
                                  !(b:num).
                                      (real_pow:real->num->real)
                                      ((real_add:real->real->real)
                                       ((real_of_num:num->real)2)
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)3)))
                                      (n:num) =
                                      (real_add:real->real->real)
                                      ((real_of_num:num->real)(a:num))
                                      ((real_mul:real->real->real)
                                       ((real_of_num:num->real)(b:num))
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)3)))
                                      ==> (?(p1:num) (p2:num).
                                               (\(y:real).
                                                    ((y:real) ==
                                                     (real_pow:real->num->real)
                                                     ((real_add:real->real->real)
                                                      ((real_of_num:num->real)2)
                                                     ((sqrt:real->real)
                                                     ((real_of_num:num->real)3)))
                                                     (n:num))
                                                    (equiv:real->real->bool)) =
                                               (\(y:real).
                                                    ((y:real) ==
                                                     (real_add:real->real->real)
                                                     ((real_of_num:num->real)
                                                     (p1:num))
                                                     ((real_mul:real->real->real)
                                                      ((real_of_num:num->real)
                                                      (p2:num))
                                                     ((sqrt:real->real)
                                                     ((real_of_num:num->real)3))))
                                                    (equiv:real->real->bool)) /\
                                               (p1:num) IN
                                               0..(q:num) - 1 /\
                                               (p2:num) IN
                                               0..(q:num) - 1) [145]
                                  proof
                                    let b be num;
                                    assume (real_pow:real->num->real)
                                           ((real_add:real->real->real)
                                            ((real_of_num:num->real)2)
                                           ((sqrt:real->real)
                                           ((real_of_num:num->real)3)))
                                           (n:num) =
                                           (real_add:real->real->real)
                                           ((real_of_num:num->real)
                                           (a:num))
                                           ((real_mul:real->real->real)
                                            ((real_of_num:num->real)
                                            (b:num))
                                           ((sqrt:real->real)
                                           ((real_of_num:num->real)3))) [146];
                                    (real_add:real->real->real)
                                    ((real_of_num:num->real)(a:num))
                                    ((real_mul:real->real->real)
                                     ((real_of_num:num->real)(b:num))
                                    ((sqrt:real->real)
                                    ((real_of_num:num->real)3))) =
                                    (real_add:real->real->real)
                                    ((real_of_num:num->real)((a:num) DIV
                                                             (q:num) *
                                                             (q:num) +
                                                             (a:num) MOD
                                                             (q:num)))
                                    ((real_mul:real->real->real)
                                     ((real_of_num:num->real)((b:num) DIV
                                                              (q:num) *
                                                              (q:num) +
                                                              (b:num) MOD
                                                              (q:num)))
                                    ((sqrt:real->real)
                                    ((real_of_num:num->real)3))) [147]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [GSYM DIVISION]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,92,121,142,146;
                                    (real_add:real->real->real)
                                    ((real_of_num:num->real)(a:num))
                                    ((real_mul:real->real->real)
                                     ((real_of_num:num->real)(b:num))
                                    ((sqrt:real->real)
                                    ((real_of_num:num->real)3))) =
                                    (real_add:real->real->real)
                                    ((real_add:real->real->real)
                                     ((real_mul:real->real->real)
                                      ((real_of_num:num->real)((a:num) DIV
                                                              (q:num)))
                                     ((real_of_num:num->real)(q:num)))
                                    ((real_of_num:num->real)((a:num) MOD
                                                             (q:num))))
                                    ((real_mul:real->real->real)
                                     ((real_add:real->real->real)
                                      ((real_mul:real->real->real)
                                       ((real_of_num:num->real)
                                       ((b:num) DIV
                                        (q:num)))
                                      ((real_of_num:num->real)(q:num)))
                                     ((real_of_num:num->real)((b:num) MOD
                                                              (q:num))))
                                    ((sqrt:real->real)
                                    ((real_of_num:num->real)3))) [148]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_ADD; REAL_OF_NUM_MUL]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,92,121,142,146,147;
                                    (integer:real->bool)
                                    ((real_of_num:num->real)((a:num) DIV
                                                             (q:num))) /\
                                    (integer:real->bool)
                                    ((real_of_num:num->real)((b:num) DIV
                                                             (q:num))) /\
                                    (real_sub:real->real->real)
                                    ((real_add:real->real->real)
                                     ((real_of_num:num->real)(a:num))
                                    ((real_mul:real->real->real)
                                     ((real_of_num:num->real)(b:num))
                                    ((sqrt:real->real)
                                    ((real_of_num:num->real)3))))
                                    ((real_add:real->real->real)
                                     ((real_of_num:num->real)((a:num) MOD
                                                              (q:num)))
                                    ((real_mul:real->real->real)
                                     ((real_of_num:num->real)((b:num) MOD
                                                              (q:num)))
                                    ((sqrt:real->real)
                                    ((real_of_num:num->real)3)))) =
                                    (real_mul:real->real->real)
                                    ((real_add:real->real->real)
                                     ((real_of_num:num->real)((a:num) DIV
                                                              (q:num)))
                                    ((real_mul:real->real->real)
                                     ((real_of_num:num->real)((b:num) DIV
                                                              (q:num)))
                                    ((sqrt:real->real)
                                    ((real_of_num:num->real)3))))
                                    ((real_of_num:num->real)(q:num)) [149]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [INTEGER_CLOSED;
  REAL_RING
    (parse_term
       "(a + b * s) - (a' + b' * s):real = (a'' + b'' * s) * q <=>\n      a + b * s = (a'' * q + a') + (b'' * q + b') * s")]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,92,121,142,146,148;
                                    ?(a':real) (b':real).
                                        (integer:real->bool) (a':real) /\
                                        (integer:real->bool) (b':real) /\
                                        (real_sub:real->real->real)
                                        ((real_add:real->real->real)
                                         ((real_of_num:num->real)
                                         (a:num))
                                        ((real_mul:real->real->real)
                                         ((real_of_num:num->real)
                                         (b:num))
                                        ((sqrt:real->real)
                                        ((real_of_num:num->real)3))))
                                        ((real_add:real->real->real)
                                         ((real_of_num:num->real)
                                         ((a:num) MOD
                                          (q:num)))
                                        ((real_mul:real->real->real)
                                         ((real_of_num:num->real)
                                         ((b:num) MOD
                                          (q:num)))
                                        ((sqrt:real->real)
                                        ((real_of_num:num->real)3)))) =
                                        (real_mul:real->real->real)
                                        ((real_add:real->real->real)
                                         (a':real)
                                        ((real_mul:real->real->real)
                                         (b':real)
                                        ((sqrt:real->real)
                                        ((real_of_num:num->real)3))))
                                        ((real_of_num:num->real)
                                        (q:num)) [150]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "&(a DIV q)"; parse_term "&(b DIV q)"]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,92,121,142,146,149;
                                    (equiv:real->real->bool)
                                    ((real_add:real->real->real)
                                     ((real_of_num:num->real)(a:num))
                                    ((real_mul:real->real->real)
                                     ((real_of_num:num->real)(b:num))
                                    ((sqrt:real->real)
                                    ((real_of_num:num->real)3))))
                                    ((real_add:real->real->real)
                                     ((real_of_num:num->real)((a:num) MOD
                                                              (q:num)))
                                    ((real_mul:real->real->real)
                                     ((real_of_num:num->real)((b:num) MOD
                                                              (q:num)))
                                    ((sqrt:real->real)
                                    ((real_of_num:num->real)3)))) [151]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),4,3,9,12,11,16,15,14,18,20,22,29,35,40,92,121,142,146,150;
                                    ((real_add:real->real->real)
                                     ((real_of_num:num->real)(a:num))
                                     ((real_mul:real->real->real)
                                      ((real_of_num:num->real)(b:num))
                                     ((sqrt:real->real)
                                     ((real_of_num:num->real)3))) ==
                                     (real_add:real->real->real)
                                     ((real_of_num:num->real)((a:num) MOD
                                                              (q:num)))
                                     ((real_mul:real->real->real)
                                      ((real_of_num:num->real)((b:num) MOD
                                                              (q:num)))
                                     ((sqrt:real->real)
                                     ((real_of_num:num->real)3))))
                                    (equiv:real->real->bool) [152]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [cong]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,92,121,142,146,151;
                                    ((real_add:real->real->real)
                                     ((real_of_num:num->real)(a:num))
                                     ((real_mul:real->real->real)
                                      ((real_of_num:num->real)(b:num))
                                     ((sqrt:real->real)
                                     ((real_of_num:num->real)3))) ==
                                     (real_add:real->real->real)
                                     ((real_of_num:num->real)((a:num) MOD
                                                              (q:num)))
                                     ((real_mul:real->real->real)
                                      ((real_of_num:num->real)((b:num) MOD
                                                              (q:num)))
                                     ((sqrt:real->real)
                                     ((real_of_num:num->real)3))))
                                    (equiv:real->real->bool)
                                    ==> (!(x:real).
                                             ((x:real) ==
                                              (real_add:real->real->real)
                                              ((real_of_num:num->real)
                                              (a:num))
                                              ((real_mul:real->real->real)
                                               ((real_of_num:num->real)
                                               (b:num))
                                              ((sqrt:real->real)
                                              ((real_of_num:num->real)3))))
                                             (equiv:real->real->bool) =
                                             ((x:real) ==
                                              (real_add:real->real->real)
                                              ((real_of_num:num->real)
                                              ((a:num) MOD
                                               (q:num)))
                                              ((real_mul:real->real->real)
                                               ((real_of_num:num->real)
                                               ((b:num) MOD
                                                (q:num)))
                                              ((sqrt:real->real)
                                              ((real_of_num:num->real)3))))
                                             (equiv:real->real->bool)) [153]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,9,12,11,16,15,14,18,20,22,29,35,40,92,121,142,146;
                                    ((real_add:real->real->real)
                                     ((real_of_num:num->real)(a:num))
                                     ((real_mul:real->real->real)
                                      ((real_of_num:num->real)(b:num))
                                     ((sqrt:real->real)
                                     ((real_of_num:num->real)3))) ==
                                     (real_add:real->real->real)
                                     ((real_of_num:num->real)((a:num) MOD
                                                              (q:num)))
                                     ((real_mul:real->real->real)
                                      ((real_of_num:num->real)((b:num) MOD
                                                              (q:num)))
                                     ((sqrt:real->real)
                                     ((real_of_num:num->real)3))))
                                    (equiv:real->real->bool) /\
                                    (((real_add:real->real->real)
                                      ((real_of_num:num->real)(a:num))
                                      ((real_mul:real->real->real)
                                       ((real_of_num:num->real)(b:num))
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)3))) ==
                                      (real_add:real->real->real)
                                      ((real_of_num:num->real)((a:num) MOD
                                                              (q:num)))
                                      ((real_mul:real->real->real)
                                       ((real_of_num:num->real)
                                       ((b:num) MOD
                                        (q:num)))
                                      ((sqrt:real->real)
                                      ((real_of_num:num->real)3))))
                                     (equiv:real->real->bool)
                                     ==> (!(x:real).
                                              ((x:real) ==
                                               (real_add:real->real->real)
                                               ((real_of_num:num->real)
                                               (a:num))
                                               ((real_mul:real->real->real)
                                                ((real_of_num:num->real)
                                                (b:num))
                                               ((sqrt:real->real)
                                               ((real_of_num:num->real)3))))
                                              (equiv:real->real->bool) =
                                              ((x:real) ==
                                               (real_add:real->real->real)
                                               ((real_of_num:num->real)
                                               ((a:num) MOD
                                                (q:num)))
                                               ((real_mul:real->real->real)
                                                ((real_of_num:num->real)
                                                ((b:num) MOD
                                                 (q:num)))
                                               ((sqrt:real->real)
                                               ((real_of_num:num->real)3))))
                                              (equiv:real->real->bool))) [154]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,3,9,12,11,16,15,14,18,20,22,29,35,40,92,121,142,146,152,153;
                                    !(x:real).
                                        ((x:real) ==
                                         (real_add:real->real->real)
                                         ((real_of_num:num->real)
                                         (a:num))
                                         ((real_mul:real->real->real)
                                          ((real_of_num:num->real)
                                          (b:num))
                                         ((sqrt:real->real)
                                         ((real_of_num:num->real)3))))
                                        (equiv:real->real->bool) =
                                        ((x:real) ==
                                         (real_add:real->real->real)
                                         ((real_of_num:num->real)
                                         ((a:num) MOD
                                          (q:num)))
                                         ((real_mul:real->real->real)
                                          ((real_of_num:num->real)
                                          ((b:num) MOD
                                           (q:num)))
                                         ((sqrt:real->real)
                                         ((real_of_num:num->real)3))))
                                        (equiv:real->real->bool) [155]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON []
     (parse_term
        "(a == b) equiv /\\\n      ((a == b) equiv ==> !x. (x == a) equiv <=> (x == b) equiv)\n      ==> !x. (x == a) equiv <=> (x == b) equiv"))),4,3,9,12,11,16,15,14,18,20,22,29,35,40,92,121,142,146,154;
                                    (\(y:real).
                                         ((y:real) ==
                                          (real_pow:real->num->real)
                                          ((real_add:real->real->real)
                                           ((real_of_num:num->real)2)
                                          ((sqrt:real->real)
                                          ((real_of_num:num->real)3)))
                                          (n:num))
                                         (equiv:real->real->bool)) =
                                    (\(y:real).
                                         ((y:real) ==
                                          (real_add:real->real->real)
                                          ((real_of_num:num->real)
                                          ((a:num) MOD
                                           (q:num)))
                                          ((real_mul:real->real->real)
                                           ((real_of_num:num->real)
                                           ((b:num) MOD
                                            (q:num)))
                                          ((sqrt:real->real)
                                          ((real_of_num:num->real)3))))
                                         (equiv:real->real->bool)) /\
                                    (a:num) MOD (q:num) IN
                                    0..(q:num) - 1 /\
                                    (b:num) MOD (q:num) IN
                                    0..(q:num) - 1 [156]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [IN_NUMSEG;
  LE_0;
  DIVISION;
  FUN_EQ_THM;
  ARITH_RULE (parse_term "a <= q - 1 <=> a = 0 \\/ a < q")]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,92,121,142,146,155;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "a MOD q"; parse_term "b MOD q"]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,92,121,142,146,156;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "b:num"))),4,3,9,12,11,16,15,14,18,20,22,29,35,40,92,121,142,145;
                                ?(p1:num) (p2:num).
                                    (\(y:real).
                                         ((y:real) ==
                                          (real_pow:real->num->real)
                                          ((real_add:real->real->real)
                                           ((real_of_num:num->real)2)
                                          ((sqrt:real->real)
                                          ((real_of_num:num->real)3)))
                                          (n:num))
                                         (equiv:real->real->bool)) =
                                    (\(y:real).
                                         ((y:real) ==
                                          (real_add:real->real->real)
                                          ((real_of_num:num->real)
                                          (p1:num))
                                          ((real_mul:real->real->real)
                                           ((real_of_num:num->real)
                                           (p2:num))
                                          ((sqrt:real->real)
                                          ((real_of_num:num->real)3))))
                                         (equiv:real->real->bool)) /\
                                    (p1:num) IN 0..(q:num) - 1 /\
                                    (p2:num) IN 0..(q:num) - 1 [157]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) (X_CHOOSE_THEN (parse_term "a:num") MP_TAC)
     (SPEC (parse_term "n:num")))),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,144;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_CROSS; GSYM REAL_POW_ITER]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,157;
                              !(x:real->bool).
                                  (x:real->bool) IN
                                  {\(y:real).
                                       ((y:real) ==
                                        (ITER:num->(real->real)->real->real)
                                        (n:num)
                                        (\(y:real).
                                             (real_mul:real->real->real)
                                             ((real_add:real->real->real)
                                              ((real_of_num:num->real)2)
                                             ((sqrt:real->real)
                                             ((real_of_num:num->real)3)))
                                             (y:real))
                                        ((real_of_num:num->real)1))
                                       (equiv:real->real->bool) | 
                                  (n:num) IN
                                  (:num)}
                                  ==> (x:real->bool) IN
                                      (IMAGE:(num#num->real->bool)->(num#num->bool)->(real->bool)->bool)
                                      (\((a:num),(b:num)) (y:real).
                                           ((y:real) ==
                                            (real_add:real->real->real)
                                            ((real_of_num:num->real)
                                            (a:num))
                                            ((real_mul:real->real->real)
                                             ((real_of_num:num->real)
                                             (b:num))
                                            ((sqrt:real->real)
                                            ((real_of_num:num->real)3))))
                                           (equiv:real->real->bool))
                                      ((0..(q:num) - 1) CROSS
                                       (0..(q:num) - 1)) [158]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_IN_GSPEC; IN_UNIV; IN_IMAGE; EXISTS_PAIR_THM]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,143;
                              {\(y:real).
                                   ((y:real) ==
                                    (ITER:num->(real->real)->real->real)
                                    (n:num)
                                    (\(y:real).
                                         (real_mul:real->real->real)
                                         ((real_add:real->real->real)
                                          ((real_of_num:num->real)2)
                                         ((sqrt:real->real)
                                         ((real_of_num:num->real)3)))
                                         (y:real))
                                    ((real_of_num:num->real)1))
                                   (equiv:real->real->bool) | (n:num) IN
                                                              (:num)} SUBSET
                              (IMAGE:(num#num->real->bool)->(num#num->bool)->(real->bool)->bool)
                              (\((a:num),(b:num)) (y:real).
                                   ((y:real) ==
                                    (real_add:real->real->real)
                                    ((real_of_num:num->real)(a:num))
                                    ((real_mul:real->real->real)
                                     ((real_of_num:num->real)(b:num))
                                    ((sqrt:real->real)
                                    ((real_of_num:num->real)3))))
                                   (equiv:real->real->bool))
                              ((0..(q:num) - 1) CROSS (0..(q:num) - 1)) /\
                              (((q:num) - 1 + 1) - 0) *
                              (((q:num) - 1 + 1) - 0) <=
                              2 EXP (p:num) - 1 [159]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SUB_ADD; SUB_0; LE_1; GSYM EXP_2; SUBSET]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,158;
                              {\(y:real).
                                   ((y:real) ==
                                    (ITER:num->(real->real)->real->real)
                                    (n:num)
                                    (\(y:real).
                                         (real_mul:real->real->real)
                                         ((real_add:real->real->real)
                                          ((real_of_num:num->real)2)
                                         ((sqrt:real->real)
                                         ((real_of_num:num->real)3)))
                                         (y:real))
                                    ((real_of_num:num->real)1))
                                   (equiv:real->real->bool) | (n:num) IN
                                                              (:num)} SUBSET
                              (IMAGE:(num#num->real->bool)->(num#num->bool)->(real->bool)->bool)
                              (\((a:num),(b:num)) (y:real).
                                   ((y:real) ==
                                    (real_add:real->real->real)
                                    ((real_of_num:num->real)(a:num))
                                    ((real_mul:real->real->real)
                                     ((real_of_num:num->real)(b:num))
                                    ((sqrt:real->real)
                                    ((real_of_num:num->real)3))))
                                   (equiv:real->real->bool))
                              ((0..(q:num) - 1) CROSS (0..(q:num) - 1)) /\
                              (FINITE:(num#num->bool)->bool)
                              ((0..(q:num) - 1) CROSS (0..(q:num) - 1)) /\
                              (CARD:(num#num->bool)->num)
                              ((0..(q:num) - 1) CROSS (0..(q:num) - 1)) <=
                              2 EXP (p:num) - 1 [160]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [CARD_CROSS; FINITE_CROSS; FINITE_NUMSEG; CARD_NUMSEG]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,159;
                              ?(t:num#num->bool).
                                  {\(y:real).
                                       ((y:real) ==
                                        (ITER:num->(real->real)->real->real)
                                        (n:num)
                                        (\(y:real).
                                             (real_mul:real->real->real)
                                             ((real_add:real->real->real)
                                              ((real_of_num:num->real)2)
                                             ((sqrt:real->real)
                                             ((real_of_num:num->real)3)))
                                             (y:real))
                                        ((real_of_num:num->real)1))
                                       (equiv:real->real->bool) | 
                                  (n:num) IN
                                  (:num)} SUBSET
                                  (IMAGE:(num#num->real->bool)->(num#num->bool)->(real->bool)->bool)
                                  (\((a:num),(b:num)) (y:real).
                                       ((y:real) ==
                                        (real_add:real->real->real)
                                        ((real_of_num:num->real)
                                        (a:num))
                                        ((real_mul:real->real->real)
                                         ((real_of_num:num->real)
                                         (b:num))
                                        ((sqrt:real->real)
                                        ((real_of_num:num->real)3))))
                                       (equiv:real->real->bool))
                                  (t:num#num->bool) /\
                                  (FINITE:(num#num->bool)->bool)
                                  (t:num#num->bool) /\
                                  (CARD:(num#num->bool)->num)
                                  (t:num#num->bool) <=
                                  2 EXP (p:num) - 1 [161]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(0..q-1) CROSS (0..q-1)")),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,160;
                              ?(f:num#num->real->bool) (t:num#num->bool).
                                  {\(y:real).
                                       ((y:real) ==
                                        (ITER:num->(real->real)->real->real)
                                        (n:num)
                                        (\(y:real).
                                             (real_mul:real->real->real)
                                             ((real_add:real->real->real)
                                              ((real_of_num:num->real)2)
                                             ((sqrt:real->real)
                                             ((real_of_num:num->real)3)))
                                             (y:real))
                                        ((real_of_num:num->real)1))
                                       (equiv:real->real->bool) | 
                                  (n:num) IN
                                  (:num)} SUBSET
                                  (IMAGE:(num#num->real->bool)->(num#num->bool)->(real->bool)->bool)
                                  (f:num#num->real->bool)
                                  (t:num#num->bool) /\
                                  (FINITE:(num#num->bool)->bool)
                                  (t:num#num->bool) /\
                                  (CARD:(num#num->bool)->num)
                                  (t:num#num->bool) <=
                                  2 EXP (p:num) - 1 [162]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\(a,b) y. (y == &a + &b * sqrt(&3)) equiv")),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,161;
                              (FINITE:((real->bool)->bool)->bool)
                              {\(y:real).
                                   ((y:real) ==
                                    (ITER:num->(real->real)->real->real)
                                    (n:num)
                                    (\(y:real).
                                         (real_mul:real->real->real)
                                         ((real_add:real->real->real)
                                          ((real_of_num:num->real)2)
                                         ((sqrt:real->real)
                                         ((real_of_num:num->real)3)))
                                         (y:real))
                                    ((real_of_num:num->real)1))
                                   (equiv:real->real->bool) | (n:num) IN
                                                              (:num)} /\
                              (CARD:((real->bool)->bool)->num)
                              {\(y:real).
                                   ((y:real) ==
                                    (ITER:num->(real->real)->real->real)
                                    (n:num)
                                    (\(y:real).
                                         (real_mul:real->real->real)
                                         ((real_add:real->real->real)
                                          ((real_of_num:num->real)2)
                                         ((sqrt:real->real)
                                         ((real_of_num:num->real)3)))
                                         (y:real))
                                    ((real_of_num:num->real)1))
                                   (equiv:real->real->bool) | (n:num) IN
                                                              (:num)} <=
                              2 EXP (p:num) - 1 [163]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (MESON [CARD_SUBSET; FINITE_SUBSET; LE_TRANS; CARD_IMAGE_LE; FINITE_IMAGE]
     (parse_term
        "!f:num#num->A t. s SUBSET IMAGE f t /\\ FINITE t /\\ CARD t <= n\n            ==> FINITE s /\\ CARD s <= n"))),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,162;
                              (FINITE:((real->bool)->bool)->bool)
                              {\(y:real).
                                   ((ITER:num->(real->real)->real->real)
                                    (n:num)
                                    (\(y:real).
                                         (real_mul:real->real->real)
                                         ((real_add:real->real->real)
                                          ((real_of_num:num->real)2)
                                         ((sqrt:real->real)
                                         ((real_of_num:num->real)3)))
                                         (y:real))
                                    ((real_of_num:num->real)1) ==
                                    (y:real))
                                   (equiv:real->real->bool) | (n:num) IN
                                                              (:num)} /\
                              (CARD:((real->bool)->bool)->num)
                              {\(y:real).
                                   ((ITER:num->(real->real)->real->real)
                                    (n:num)
                                    (\(y:real).
                                         (real_mul:real->real->real)
                                         ((real_add:real->real->real)
                                          ((real_of_num:num->real)2)
                                         ((sqrt:real->real)
                                         ((real_of_num:num->real)3)))
                                         (y:real))
                                    ((real_of_num:num->real)1) ==
                                    (y:real))
                                   (equiv:real->real->bool) | (n:num) IN
                                                              (:num)} <=
                              2 EXP (p:num) - 1 /\
                              ((real_of_num:num->real)1 ==
                               (real_of_num:num->real)1)
                              (equiv:real->real->bool) /\
                              (!(x:real) (y:real).
                                   ((x:real) == (y:real))
                                   (equiv:real->real->bool)
                                   ==> ((y:real) == (x:real))
                                       (equiv:real->real->bool)) /\
                              (!(x:real) (y:real) (z:real).
                                   ((x:real) == (y:real))
                                   (equiv:real->real->bool) /\
                                   ((y:real) == (z:real))
                                   (equiv:real->real->bool)
                                   ==> ((x:real) == (z:real))
                                       (equiv:real->real->bool)) /\
                              (!(x:real) (y:real).
                                   ((\(y:real).
                                         (real_mul:real->real->real)
                                         ((real_add:real->real->real)
                                          ((real_of_num:num->real)2)
                                         ((sqrt:real->real)
                                         ((real_of_num:num->real)3)))
                                         (y:real))
                                    (x:real) ==
                                    (\(y:real).
                                         (real_mul:real->real->real)
                                         ((real_add:real->real->real)
                                          ((real_of_num:num->real)2)
                                         ((sqrt:real->real)
                                         ((real_of_num:num->real)3)))
                                         (y:real))
                                    (y:real))
                                   (equiv:real->real->bool) =
                                   ((x:real) == (y:real))
                                   (equiv:real->real->bool)) [164]
                                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,163;
                              (!(f:real->real) (z:real) (k:num).
                                   (FINITE:((real->bool)->bool)->bool)
                                   {\(y:real).
                                        ((ITER:num->(real->real)->real->real)
                                         (n:num)
                                         (f:real->real)
                                         (z:real) ==
                                         (y:real))
                                        (equiv:real->real->bool) | 
                                   (n:num) IN
                                   (:num)} /\
                                   (CARD:((real->bool)->bool)->num)
                                   {\(y:real).
                                        ((ITER:num->(real->real)->real->real)
                                         (n:num)
                                         (f:real->real)
                                         (z:real) ==
                                         (y:real))
                                        (equiv:real->real->bool) | 
                                   (n:num) IN
                                   (:num)} <=
                                   (k:num) /\
                                   ((z:real) == (z:real))
                                   (equiv:real->real->bool) /\
                                   (!(x:real) (y:real).
                                        ((x:real) == (y:real))
                                        (equiv:real->real->bool)
                                        ==> ((y:real) == (x:real))
                                            (equiv:real->real->bool)) /\
                                   (!(x:real) (y:real) (z:real).
                                        ((x:real) == (y:real))
                                        (equiv:real->real->bool) /\
                                        ((y:real) == (z:real))
                                        (equiv:real->real->bool)
                                        ==> ((x:real) == (z:real))
                                            (equiv:real->real->bool)) /\
                                   (!(x:real) (y:real).
                                        ((f:real->real) (x:real) ==
                                         (f:real->real) (y:real))
                                        (equiv:real->real->bool) =
                                        ((x:real) == (y:real))
                                        (equiv:real->real->bool))
                                   ==> (?(d:num).
                                            0 < (d:num) /\
                                            (d:num) <= (k:num) /\
                                            (!(n:num).
                                                 ((ITER:num->(real->real)->real->real)
                                                  (n:num)
                                                  (f:real->real)
                                                  (z:real) ==
                                                  (z:real))
                                                 (equiv:real->real->bool) =
                                                 (num_divides:num->num->bool)
                                                 (d:num)
                                                 (n:num))))
                              ==> (?(k:num).
                                       0 < (k:num) /\
                                       (k:num) <= 2 EXP (p:num) - 1 /\
                                       (!(n:num).
                                            ((ITER:num->(real->real)->real->real)
                                             (n:num)
                                             (\(y:real).
                                                  (real_mul:real->real->real)
                                                  ((real_add:real->real->real)
                                                   ((real_of_num:num->real)2)
                                                  ((sqrt:real->real)
                                                  ((real_of_num:num->real)3)))
                                                  (y:real))
                                             ((real_of_num:num->real)1) ==
                                             (real_of_num:num->real)1)
                                            (equiv:real->real->bool) =
                                            (num_divides:num->num->bool)
                                            (k:num)
                                            (n:num))) [165]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,164;
                              (!(f:real->real) (z:real) (k:num).
                                   (FINITE:((real->bool)->bool)->bool)
                                   {(\(x:real) (y:real).
                                         ((x:real) == (y:real))
                                         (equiv:real->real->bool))
                                    ((ITER:num->(real->real)->real->real)
                                     (n:num)
                                     (f:real->real)
                                    (z:real)) | (n:num) IN (:num)} /\
                                   (CARD:((real->bool)->bool)->num)
                                   {(\(x:real) (y:real).
                                         ((x:real) == (y:real))
                                         (equiv:real->real->bool))
                                    ((ITER:num->(real->real)->real->real)
                                     (n:num)
                                     (f:real->real)
                                    (z:real)) | (n:num) IN (:num)} <=
                                   (k:num) /\
                                   (\(x:real) (y:real).
                                        ((x:real) == (y:real))
                                        (equiv:real->real->bool))
                                   (z:real)
                                   (z:real) /\
                                   (!(x:real) (y:real).
                                        (\(x:real) (y:real).
                                             ((x:real) == (y:real))
                                             (equiv:real->real->bool))
                                        (x:real)
                                        (y:real)
                                        ==> (\(x:real) (y:real).
                                                 ((x:real) == (y:real))
                                                 (equiv:real->real->bool))
                                            (y:real)
                                            (x:real)) /\
                                   (!(x:real) (y:real) (z:real).
                                        (\(x:real) (y:real).
                                             ((x:real) == (y:real))
                                             (equiv:real->real->bool))
                                        (x:real)
                                        (y:real) /\
                                        (\(x:real) (y:real).
                                             ((x:real) == (y:real))
                                             (equiv:real->real->bool))
                                        (y:real)
                                        (z:real)
                                        ==> (\(x:real) (y:real).
                                                 ((x:real) == (y:real))
                                                 (equiv:real->real->bool))
                                            (x:real)
                                            (z:real)) /\
                                   (!(x:real) (y:real).
                                        (\(x:real) (y:real).
                                             ((x:real) == (y:real))
                                             (equiv:real->real->bool))
                                        ((f:real->real) (x:real))
                                        ((f:real->real) (y:real)) =
                                        (\(x:real) (y:real).
                                             ((x:real) == (y:real))
                                             (equiv:real->real->bool))
                                        (x:real)
                                        (y:real))
                                   ==> (?(d:num).
                                            0 < (d:num) /\
                                            (d:num) <= (k:num) /\
                                            (!(n:num).
                                                 (\(x:real) (y:real).
                                                      ((x:real) ==
                                                       (y:real))
                                                      (equiv:real->real->bool))
                                                 ((ITER:num->(real->real)->real->real)
                                                  (n:num)
                                                  (f:real->real)
                                                 (z:real))
                                                 (z:real) =
                                                 (num_divides:num->num->bool)
                                                 (d:num)
                                                 (n:num))))
                              ==> (?(k:num).
                                       0 < (k:num) /\
                                       (k:num) <= 2 EXP (p:num) - 1 /\
                                       (!(n:num).
                                            ((real_pow:real->num->real)
                                             ((real_add:real->real->real)
                                              ((real_of_num:num->real)2)
                                             ((sqrt:real->real)
                                             ((real_of_num:num->real)3)))
                                             (n:num) ==
                                             (real_of_num:num->real)1)
                                            (equiv:real->real->bool) =
                                            (num_divides:num->num->bool)
                                            (k:num)
                                            (n:num))) [166]
                                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_ITER])),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,165;
                              ?(k:num).
                                  0 < (k:num) /\
                                  (k:num) <= 2 EXP (p:num) - 1 /\
                                  (!(n:num).
                                       ((real_pow:real->num->real)
                                        ((real_add:real->real->real)
                                         ((real_of_num:num->real)2)
                                        ((sqrt:real->real)
                                        ((real_of_num:num->real)3)))
                                        (n:num) ==
                                        (real_of_num:num->real)1)
                                       (equiv:real->real->bool) =
                                       (num_divides:num->num->bool)
                                       (k:num)
                                       (n:num)) [167]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "\\x y:real. (x == y) equiv") ORDER_EXISTENCE_CARD)),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,166;
                              !(k:num).
                                  (!(n:num).
                                       ((real_pow:real->num->real)
                                        ((real_add:real->real->real)
                                         ((real_of_num:num->real)2)
                                        ((sqrt:real->real)
                                        ((real_of_num:num->real)3)))
                                        (n:num) ==
                                        (real_of_num:num->real)1)
                                       (equiv:real->real->bool) =
                                       (num_divides:num->num->bool)
                                       (k:num)
                                       (n:num))
                                  ==> (k:num) <= 2 EXP (p:num) - 1
                                  ==> 0 < (k:num)
                                  ==> (F:bool) [168]
                              proof
                                let k be num;
                                assume !(n:num).
                                           ((real_pow:real->num->real)
                                            ((real_add:real->real->real)
                                             ((real_of_num:num->real)2)
                                            ((sqrt:real->real)
                                            ((real_of_num:num->real)3)))
                                            (n:num) ==
                                            (real_of_num:num->real)1)
                                           (equiv:real->real->bool) =
                                           (num_divides:num->num->bool)
                                           (k:num)
                                           (n:num) [169];
                                assume (k:num) <= 2 EXP (p:num) - 1 [170];
                                assume 0 < (k:num) [171];
                                (num_divides:num->num->bool) (k:num)
                                (2 EXP (p:num)) [172]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169;
                                !(i:num).
                                    (k:num) = 2 EXP (i:num)
                                    ==> (i:num) < (p:num)
                                    ==> (F:bool) [173]
                                proof
                                  let i be num;
                                  assume (k:num) = 2 EXP (i:num) [174];
                                  assume (i:num) < (p:num) [175];
                                  (i:num) <= (p:num) - 1 [176]
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [ARITH_RULE (parse_term "i < p ==> i <= p - 1")]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174;
                                  (num_divides:num->num->bool)
                                  (2 EXP (i:num))
                                  (2 EXP ((p:num) - 1)) [177]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [DIVIDES_EXP_LE; LE_REFL]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,176;
                                  ((real_pow:real->num->real)
                                   ((real_add:real->real->real)
                                    ((real_of_num:num->real)2)
                                   ((sqrt:real->real)
                                   ((real_of_num:num->real)3)))
                                   (2 EXP ((p:num) - 1)) ==
                                   (real_of_num:num->real)1)
                                  (equiv:real->real->bool) [178]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,177;
                                  ((real_pow:real->num->real)
                                   ((real_add:real->real->real)
                                    ((real_of_num:num->real)2)
                                   ((sqrt:real->real)
                                   ((real_of_num:num->real)3)))
                                   (2 EXP ((p:num) - 1)) ==
                                   (real_of_num:num->real)1)
                                  (equiv:real->real->bool)
                                  ==> (F:bool) [179]
                                  proof
                                    assume ((real_pow:real->num->real)
                                            ((real_add:real->real->real)
                                             ((real_of_num:num->real)2)
                                            ((sqrt:real->real)
                                            ((real_of_num:num->real)3)))
                                            (2 EXP ((p:num) - 1)) ==
                                            (real_of_num:num->real)1)
                                           (equiv:real->real->bool) [180];
                                    ((real_of_num:num->real)1 ==
                                     (real_neg:real->real)
                                     ((real_of_num:num->real)1))
                                    (equiv:real->real->bool) [181]
                                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180;
                                    !(a:real) (b:real).
                                        ~((integer:real->bool) (a:real) /\
                                          (integer:real->bool) (b:real) /\
                                          (real_sub:real->real->real)
                                          ((real_of_num:num->real)1)
                                          ((real_neg:real->real)
                                          ((real_of_num:num->real)1)) =
                                          (real_mul:real->real->real)
                                          ((real_add:real->real->real)
                                           (a:real)
                                          ((real_mul:real->real->real)
                                           (b:real)
                                          ((sqrt:real->real)
                                          ((real_of_num:num->real)3))))
                                          ((real_of_num:num->real)
                                          (q:num))) [182]
                                    proof
                                      let a b be real;
                                      (integer:real->bool) (b:real)
                                      ==> (integer:real->bool) (a:real)
                                      ==> (real_sub:real->real->real)
                                          ((real_of_num:num->real)1)
                                          ((real_neg:real->real)
                                          ((real_of_num:num->real)1)) =
                                          (real_mul:real->real->real)
                                          ((real_add:real->real->real)
                                           (a:real)
                                          ((real_mul:real->real->real)
                                           (b:real)
                                          ((sqrt:real->real)
                                          ((real_of_num:num->real)3))))
                                          ((real_of_num:num->real)
                                          (q:num))
                                      ==> (F:bool) [183]
                                      proof
                                        assume (integer:real->bool)
                                               (b:real) [184];
                                        assume (integer:real->bool)
                                               (a:real) [185];
                                        (b:real) =
                                        (real_of_num:num->real)0
                                        ==> ~((real_of_num:num->real)2 =
                                              (real_mul:real->real->real)
                                              ((real_add:real->real->real)
                                               (a:real)
                                              ((real_mul:real->real->real)
                                               (b:real)
                                              ((sqrt:real->real)
                                              ((real_of_num:num->real)3))))
                                              ((real_of_num:num->real)
                                              (q:num))) [186]
                                        proof
                                          assume (b:real) =
                                                 (real_of_num:num->real)0 [187];
                                          ?(q:num).
                                              (real_abs:real->real)
                                              (a:real) =
                                              (real_of_num:num->real)
                                              (q:num) [188]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [integer]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,185,184,187;
                                          !(q':num).
                                              ~((real_abs:real->real)
                                                ((real_of_num:num->real)2) =
                                                (real_mul:real->real->real)
                                                ((real_of_num:num->real)
                                                (q':num))
                                                ((real_abs:real->real)
                                                ((real_of_num:num->real)
                                                (q:num)))) [189]
                                          proof
                                            let q' be num;
                                            (q':num) * (q:num) = 2
                                            ==> (F:bool) [190]
                                            proof
                                              assume (q':num) * (q:num) =
                                                     2 [191];
                                              ?(x:num).
                                                  2 = (q:num) * (x:num) [192]
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MULT_SYM]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,185,184,187,191;
                                              (num_divides:num->num->bool)
                                              (q:num)
                                              2 [193]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [divides]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,185,184,187,191,192;
                                              (q':num) * 1 = 2
                                              ==> (b:real) =
                                                  (real_of_num:num->real)0
                                              ==> (integer:real->bool)
                                                  (b:real)
                                              ==> (integer:real->bool)
                                                  (a:real)
                                              ==> ((real_pow:real->num->real)
                                                   ((real_add:real->real->real)
                                                    ((real_of_num:num->real)2)
                                                   ((sqrt:real->real)
                                                   ((real_of_num:num->real)3)))
                                                   (2 EXP
                                                    ((p:num) - 1)) ==
                                                   (real_of_num:num->real)1)
                                                  (equiv:real->real->bool)
                                              ==> (k:num) =
                                                  2 EXP (i:num)
                                              ==> (i:num) < (p:num)
                                              ==> (!(n:num).
                                                       ((real_pow:real->num->real)
                                                        ((real_add:real->real->real)
                                                         ((real_of_num:num->real)2)
                                                        ((sqrt:real->real)
                                                        ((real_of_num:num->real)3)))
                                                        (n:num) ==
                                                        (real_of_num:num->real)1)
                                                       (equiv:real->real->bool) =
                                                       (num_divides:num->num->bool)
                                                       (k:num)
                                                       (n:num))
                                              ==> (k:num) <=
                                                  2 EXP (p:num) - 1
                                              ==> 0 < (k:num)
                                              ==> ((real_pow:real->num->real)
                                                   ((real_add:real->real->real)
                                                    ((real_of_num:num->real)2)
                                                   ((sqrt:real->real)
                                                   ((real_of_num:num->real)3)))
                                                   (2 EXP (p:num)) ==
                                                   (real_of_num:num->real)1)
                                                  (equiv:real->real->bool)
                                              ==> ((real_pow:real->num->real)
                                                   ((real_add:real->real->real)
                                                    ((real_of_num:num->real)2)
                                                   ((sqrt:real->real)
                                                   ((real_of_num:num->real)3)))
                                                   (2 EXP
                                                    ((p:num) - 1)) ==
                                                   (real_neg:real->real)
                                                   ((real_of_num:num->real)1))
                                                  (equiv:real->real->bool)
                                              ==> (!(x:real) (y:real).
                                                       ((real_mul:real->real->real)
                                                        ((real_add:real->real->real)
                                                         ((real_of_num:num->real)2)
                                                        ((sqrt:real->real)
                                                        ((real_of_num:num->real)3)))
                                                        (x:real) ==
                                                        (real_mul:real->real->real)
                                                        ((real_add:real->real->real)
                                                         ((real_of_num:num->real)2)
                                                        ((sqrt:real->real)
                                                        ((real_of_num:num->real)3)))
                                                        (y:real))
                                                       (equiv:real->real->bool) =
                                                       ((x:real) ==
                                                        (y:real))
                                                       (equiv:real->real->bool))
                                              ==> (!(k:num).
                                                       ?(a:num) 
                                                           (b:num).
                                                           (real_pow:real->num->real)
                                                           ((real_add:real->real->real)
                                                            ((real_of_num:num->real)2)
                                                           ((sqrt:real->real)
                                                           ((real_of_num:num->real)3)))
                                                           (k:num) =
                                                           (real_add:real->real->real)
                                                           ((real_of_num:num->real)
                                                           (a:num))
                                                           ((real_mul:real->real->real)
                                                            ((real_of_num:num->real)
                                                            (b:num))
                                                           ((sqrt:real->real)
                                                           ((real_of_num:num->real)3))))
                                              ==> (!(x:real) (y:real) 
                                                       (z:real).
                                                       ((x:real) ==
                                                        (y:real))
                                                       (equiv:real->real->bool) /\
                                                       ((y:real) ==
                                                        (z:real))
                                                       (equiv:real->real->bool)
                                                       ==> ((x:real) ==
                                                            (z:real))
                                                           (equiv:real->real->bool))
                                              ==> (!(x:real) (y:real).
                                                       ((x:real) ==
                                                        (y:real))
                                                       (equiv:real->real->bool) =
                                                       ((y:real) ==
                                                        (x:real))
                                                       (equiv:real->real->bool))
                                              ==> (!(x:real).
                                                       ((x:real) ==
                                                        (x:real))
                                                       (equiv:real->real->bool))
                                              ==> (\(x:real) (y:real).
                                                       ?(a:real) 
                                                           (b:real).
                                                           (integer:real->bool)
                                                           (a:real) /\
                                                           (integer:real->bool)
                                                           (b:real) /\
                                                           (real_sub:real->real->real)
                                                           (x:real)
                                                           (y:real) =
                                                           (real_mul:real->real->real)
                                                           ((real_add:real->real->real)
                                                            (a:real)
                                                           ((real_mul:real->real->real)
                                                            (b:real)
                                                           ((sqrt:real->real)
                                                           ((real_of_num:num->real)3))))
                                                           ((real_of_num:num->real)1)) =
                                                  (equiv:real->real->bool)
                                              ==> ~(1 = 0)
                                              ==> 2 <= 1
                                              ==> 1 EXP 2 <=
                                                  2 EXP (p:num) - 1
                                              ==> (num_divides:num->num->bool)
                                                  1
                                                  (2 EXP (p:num) - 1)
                                              ==> (prime:num->bool) 1
                                              ==> (F:bool) [194]
                                              proof
                                                assume (q':num) * 1 = 2 [195];
                                                assume (b:real) =
                                                       (real_of_num:num->real)0 [196];
                                                assume (integer:real->bool)
                                                       (b:real) [197];
                                                assume (integer:real->bool)
                                                       (a:real) [198];
                                                assume ((real_pow:real->num->real)
                                                        ((real_add:real->real->real)
                                                         ((real_of_num:num->real)2)
                                                        ((sqrt:real->real)
                                                        ((real_of_num:num->real)3)))
                                                        (2 EXP
                                                         ((p:num) - 1)) ==
                                                        (real_of_num:num->real)1)
                                                       (equiv:real->real->bool) [199];
                                                assume (k:num) =
                                                       2 EXP (i:num) [200];
                                                assume (i:num) <
                                                       (p:num) [201];
                                                assume !(n:num).
                                                           ((real_pow:real->num->real)
                                                            ((real_add:real->real->real)
                                                             ((real_of_num:num->real)2)
                                                            ((sqrt:real->real)
                                                            ((real_of_num:num->real)3)))
                                                            (n:num) ==
                                                            (real_of_num:num->real)1)
                                                           (equiv:real->real->bool) =
                                                           (num_divides:num->num->bool)
                                                           (k:num)
                                                           (n:num) [202];
                                                assume (k:num) <=
                                                       2 EXP (p:num) -
                                                       1 [203];
                                                assume 0 < (k:num) [204];
                                                assume ((real_pow:real->num->real)
                                                        ((real_add:real->real->real)
                                                         ((real_of_num:num->real)2)
                                                        ((sqrt:real->real)
                                                        ((real_of_num:num->real)3)))
                                                        (2 EXP (p:num)) ==
                                                        (real_of_num:num->real)1)
                                                       (equiv:real->real->bool) [205];
                                                assume ((real_pow:real->num->real)
                                                        ((real_add:real->real->real)
                                                         ((real_of_num:num->real)2)
                                                        ((sqrt:real->real)
                                                        ((real_of_num:num->real)3)))
                                                        (2 EXP
                                                         ((p:num) - 1)) ==
                                                        (real_neg:real->real)
                                                        ((real_of_num:num->real)1))
                                                       (equiv:real->real->bool) [206];
                                                assume !(x:real) 
                                                           (y:real).
                                                           ((real_mul:real->real->real)
                                                            ((real_add:real->real->real)
                                                             ((real_of_num:num->real)2)
                                                            ((sqrt:real->real)
                                                            ((real_of_num:num->real)3)))
                                                            (x:real) ==
                                                            (real_mul:real->real->real)
                                                            ((real_add:real->real->real)
                                                             ((real_of_num:num->real)2)
                                                            ((sqrt:real->real)
                                                            ((real_of_num:num->real)3)))
                                                            (y:real))
                                                           (equiv:real->real->bool) =
                                                           ((x:real) ==
                                                            (y:real))
                                                           (equiv:real->real->bool) [207];
                                                assume !(k:num).
                                                           ?(a:num) 
                                                               (b:num).
                                                               (real_pow:real->num->real)
                                                               (
                                                               (real_add:real->real->real)
                                                               (
                                                               (real_of_num:num->real)2)
                                                               (
                                                               (sqrt:real->real)
                                                               (
                                                               (real_of_num:num->real)3)))
                                                               (k:num) =
                                                               (real_add:real->real->real)
                                                               (
                                                               (real_of_num:num->real)
                                                               (a:num))
                                                               (
                                                               (real_mul:real->real->real)
                                                               (
                                                               (real_of_num:num->real)
                                                               (b:num))
                                                               (
                                                               (sqrt:real->real)
                                                               (
                                                               (real_of_num:num->real)3))) [208];
                                                assume !(x:real) 
                                                           (y:real) 
                                                           (z:real).
                                                           ((x:real) ==
                                                            (y:real))
                                                           (equiv:real->real->bool) /\
                                                           ((y:real) ==
                                                            (z:real))
                                                           (equiv:real->real->bool)
                                                           ==> ((x:real) ==
                                                               (z:real))
                                                               (equiv:real->real->bool) [209];
                                                assume !(x:real) 
                                                           (y:real).
                                                           ((x:real) ==
                                                            (y:real))
                                                           (equiv:real->real->bool) =
                                                           ((y:real) ==
                                                            (x:real))
                                                           (equiv:real->real->bool) [210];
                                                assume !(x:real).
                                                           ((x:real) ==
                                                            (x:real))
                                                           (equiv:real->real->bool) [211];
                                                assume (\(x:real) 
                                                            (y:real).
                                                            ?(a:real) 
                                                               (b:real).
                                                               (integer:real->bool)
                                                               (a:real) /\
                                                               (integer:real->bool)
                                                               (b:real) /\
                                                               (real_sub:real->real->real)
                                                               (x:real)
                                                               (y:real) =
                                                               (real_mul:real->real->real)
                                                               (
                                                               (real_add:real->real->real)
                                                               (a:real)
                                                               (
                                                               (real_mul:real->real->real)
                                                               (b:real)
                                                               (
                                                               (sqrt:real->real)
                                                               (
                                                               (real_of_num:num->real)3))))
                                                               (
                                                               (real_of_num:num->real)1)) =
                                                       (equiv:real->real->bool) [212];
                                                assume ~(1 = 0) [213];
                                                assume 2 <= 1 [214];
                                                assume 1 EXP 2 <=
                                                       2 EXP (p:num) -
                                                       1 [215];
                                                assume (num_divides:num->num->bool)
                                                       1
                                                       (2 EXP (p:num) -
                                                        1) [216];
                                                assume (prime:num->bool)
                                                       1 [217];
                                              qed
                                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NUM_REDUCE_CONV (parse_term "2 <= 1")]),4,3,9,12,11,217,216,215,214,213,212,211,210,209,208,207,206,205,204,203,202,201,200,199,198,197,196,195;
                                              (q':num) * 2 = 2
                                              ==> (b:real) =
                                                  (real_of_num:num->real)0
                                              ==> (integer:real->bool)
                                                  (b:real)
                                              ==> (integer:real->bool)
                                                  (a:real)
                                              ==> ((real_pow:real->num->real)
                                                   ((real_add:real->real->real)
                                                    ((real_of_num:num->real)2)
                                                   ((sqrt:real->real)
                                                   ((real_of_num:num->real)3)))
                                                   (2 EXP
                                                    ((p:num) - 1)) ==
                                                   (real_of_num:num->real)1)
                                                  (equiv:real->real->bool)
                                              ==> (k:num) =
                                                  2 EXP (i:num)
                                              ==> (i:num) < (p:num)
                                              ==> (!(n:num).
                                                       ((real_pow:real->num->real)
                                                        ((real_add:real->real->real)
                                                         ((real_of_num:num->real)2)
                                                        ((sqrt:real->real)
                                                        ((real_of_num:num->real)3)))
                                                        (n:num) ==
                                                        (real_of_num:num->real)1)
                                                       (equiv:real->real->bool) =
                                                       (num_divides:num->num->bool)
                                                       (k:num)
                                                       (n:num))
                                              ==> (k:num) <=
                                                  2 EXP (p:num) - 1
                                              ==> 0 < (k:num)
                                              ==> ((real_pow:real->num->real)
                                                   ((real_add:real->real->real)
                                                    ((real_of_num:num->real)2)
                                                   ((sqrt:real->real)
                                                   ((real_of_num:num->real)3)))
                                                   (2 EXP (p:num)) ==
                                                   (real_of_num:num->real)1)
                                                  (equiv:real->real->bool)
                                              ==> ((real_pow:real->num->real)
                                                   ((real_add:real->real->real)
                                                    ((real_of_num:num->real)2)
                                                   ((sqrt:real->real)
                                                   ((real_of_num:num->real)3)))
                                                   (2 EXP
                                                    ((p:num) - 1)) ==
                                                   (real_neg:real->real)
                                                   ((real_of_num:num->real)1))
                                                  (equiv:real->real->bool)
                                              ==> (!(x:real) (y:real).
                                                       ((real_mul:real->real->real)
                                                        ((real_add:real->real->real)
                                                         ((real_of_num:num->real)2)
                                                        ((sqrt:real->real)
                                                        ((real_of_num:num->real)3)))
                                                        (x:real) ==
                                                        (real_mul:real->real->real)
                                                        ((real_add:real->real->real)
                                                         ((real_of_num:num->real)2)
                                                        ((sqrt:real->real)
                                                        ((real_of_num:num->real)3)))
                                                        (y:real))
                                                       (equiv:real->real->bool) =
                                                       ((x:real) ==
                                                        (y:real))
                                                       (equiv:real->real->bool))
                                              ==> (!(k:num).
                                                       ?(a:num) 
                                                           (b:num).
                                                           (real_pow:real->num->real)
                                                           ((real_add:real->real->real)
                                                            ((real_of_num:num->real)2)
                                                           ((sqrt:real->real)
                                                           ((real_of_num:num->real)3)))
                                                           (k:num) =
                                                           (real_add:real->real->real)
                                                           ((real_of_num:num->real)
                                                           (a:num))
                                                           ((real_mul:real->real->real)
                                                            ((real_of_num:num->real)
                                                            (b:num))
                                                           ((sqrt:real->real)
                                                           ((real_of_num:num->real)3))))
                                              ==> (!(x:real) (y:real) 
                                                       (z:real).
                                                       ((x:real) ==
                                                        (y:real))
                                                       (equiv:real->real->bool) /\
                                                       ((y:real) ==
                                                        (z:real))
                                                       (equiv:real->real->bool)
                                                       ==> ((x:real) ==
                                                            (z:real))
                                                           (equiv:real->real->bool))
                                              ==> (!(x:real) (y:real).
                                                       ((x:real) ==
                                                        (y:real))
                                                       (equiv:real->real->bool) =
                                                       ((y:real) ==
                                                        (x:real))
                                                       (equiv:real->real->bool))
                                              ==> (!(x:real).
                                                       ((x:real) ==
                                                        (x:real))
                                                       (equiv:real->real->bool))
                                              ==> (\(x:real) (y:real).
                                                       ?(a:real) 
                                                           (b:real).
                                                           (integer:real->bool)
                                                           (a:real) /\
                                                           (integer:real->bool)
                                                           (b:real) /\
                                                           (real_sub:real->real->real)
                                                           (x:real)
                                                           (y:real) =
                                                           (real_mul:real->real->real)
                                                           ((real_add:real->real->real)
                                                            (a:real)
                                                           ((real_mul:real->real->real)
                                                            (b:real)
                                                           ((sqrt:real->real)
                                                           ((real_of_num:num->real)3))))
                                                           ((real_of_num:num->real)2)) =
                                                  (equiv:real->real->bool)
                                              ==> ~(2 = 0)
                                              ==> 2 <= 2
                                              ==> 2 EXP 2 <=
                                                  2 EXP (p:num) - 1
                                              ==> (num_divides:num->num->bool)
                                                  2
                                                  (2 EXP (p:num) - 1)
                                              ==> (prime:num->bool) 2
                                              ==> (F:bool) [218]
                                              proof
                                                assume (q':num) * 2 = 2 [219];
                                                assume (b:real) =
                                                       (real_of_num:num->real)0 [220];
                                                assume (integer:real->bool)
                                                       (b:real) [221];
                                                assume (integer:real->bool)
                                                       (a:real) [222];
                                                assume ((real_pow:real->num->real)
                                                        ((real_add:real->real->real)
                                                         ((real_of_num:num->real)2)
                                                        ((sqrt:real->real)
                                                        ((real_of_num:num->real)3)))
                                                        (2 EXP
                                                         ((p:num) - 1)) ==
                                                        (real_of_num:num->real)1)
                                                       (equiv:real->real->bool) [223];
                                                assume (k:num) =
                                                       2 EXP (i:num) [224];
                                                assume (i:num) <
                                                       (p:num) [225];
                                                assume !(n:num).
                                                           ((real_pow:real->num->real)
                                                            ((real_add:real->real->real)
                                                             ((real_of_num:num->real)2)
                                                            ((sqrt:real->real)
                                                            ((real_of_num:num->real)3)))
                                                            (n:num) ==
                                                            (real_of_num:num->real)1)
                                                           (equiv:real->real->bool) =
                                                           (num_divides:num->num->bool)
                                                           (k:num)
                                                           (n:num) [226];
                                                assume (k:num) <=
                                                       2 EXP (p:num) -
                                                       1 [227];
                                                assume 0 < (k:num) [228];
                                                assume ((real_pow:real->num->real)
                                                        ((real_add:real->real->real)
                                                         ((real_of_num:num->real)2)
                                                        ((sqrt:real->real)
                                                        ((real_of_num:num->real)3)))
                                                        (2 EXP (p:num)) ==
                                                        (real_of_num:num->real)1)
                                                       (equiv:real->real->bool) [229];
                                                assume ((real_pow:real->num->real)
                                                        ((real_add:real->real->real)
                                                         ((real_of_num:num->real)2)
                                                        ((sqrt:real->real)
                                                        ((real_of_num:num->real)3)))
                                                        (2 EXP
                                                         ((p:num) - 1)) ==
                                                        (real_neg:real->real)
                                                        ((real_of_num:num->real)1))
                                                       (equiv:real->real->bool) [230];
                                                assume !(x:real) 
                                                           (y:real).
                                                           ((real_mul:real->real->real)
                                                            ((real_add:real->real->real)
                                                             ((real_of_num:num->real)2)
                                                            ((sqrt:real->real)
                                                            ((real_of_num:num->real)3)))
                                                            (x:real) ==
                                                            (real_mul:real->real->real)
                                                            ((real_add:real->real->real)
                                                             ((real_of_num:num->real)2)
                                                            ((sqrt:real->real)
                                                            ((real_of_num:num->real)3)))
                                                            (y:real))
                                                           (equiv:real->real->bool) =
                                                           ((x:real) ==
                                                            (y:real))
                                                           (equiv:real->real->bool) [231];
                                                assume !(k:num).
                                                           ?(a:num) 
                                                               (b:num).
                                                               (real_pow:real->num->real)
                                                               (
                                                               (real_add:real->real->real)
                                                               (
                                                               (real_of_num:num->real)2)
                                                               (
                                                               (sqrt:real->real)
                                                               (
                                                               (real_of_num:num->real)3)))
                                                               (k:num) =
                                                               (real_add:real->real->real)
                                                               (
                                                               (real_of_num:num->real)
                                                               (a:num))
                                                               (
                                                               (real_mul:real->real->real)
                                                               (
                                                               (real_of_num:num->real)
                                                               (b:num))
                                                               (
                                                               (sqrt:real->real)
                                                               (
                                                               (real_of_num:num->real)3))) [232];
                                                assume !(x:real) 
                                                           (y:real) 
                                                           (z:real).
                                                           ((x:real) ==
                                                            (y:real))
                                                           (equiv:real->real->bool) /\
                                                           ((y:real) ==
                                                            (z:real))
                                                           (equiv:real->real->bool)
                                                           ==> ((x:real) ==
                                                               (z:real))
                                                               (equiv:real->real->bool) [233];
                                                assume !(x:real) 
                                                           (y:real).
                                                           ((x:real) ==
                                                            (y:real))
                                                           (equiv:real->real->bool) =
                                                           ((y:real) ==
                                                            (x:real))
                                                           (equiv:real->real->bool) [234];
                                                assume !(x:real).
                                                           ((x:real) ==
                                                            (x:real))
                                                           (equiv:real->real->bool) [235];
                                                assume (\(x:real) 
                                                            (y:real).
                                                            ?(a:real) 
                                                               (b:real).
                                                               (integer:real->bool)
                                                               (a:real) /\
                                                               (integer:real->bool)
                                                               (b:real) /\
                                                               (real_sub:real->real->real)
                                                               (x:real)
                                                               (y:real) =
                                                               (real_mul:real->real->real)
                                                               (
                                                               (real_add:real->real->real)
                                                               (a:real)
                                                               (
                                                               (real_mul:real->real->real)
                                                               (b:real)
                                                               (
                                                               (sqrt:real->real)
                                                               (
                                                               (real_of_num:num->real)3))))
                                                               (
                                                               (real_of_num:num->real)2)) =
                                                       (equiv:real->real->bool) [236];
                                                assume ~(2 = 0) [237];
                                                assume 2 <= 2 [238];
                                                assume 2 EXP 2 <=
                                                       2 EXP (p:num) -
                                                       1 [239];
                                                assume (num_divides:num->num->bool)
                                                       2
                                                       (2 EXP (p:num) -
                                                        1) [240];
                                                assume (prime:num->bool)
                                                       2 [241];
                                                (num_divides:num->num->bool)
                                                2
                                                (2 EXP (p:num) - 1) /\
                                                (num_divides:num->num->bool)
                                                2
                                                2 [242]
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [DIVIDES_REFL]),4,3,9,12,11,241,240,239,238,237,236,235,234,233,232,231,230,229,228,227,226,225,224,223,222,221,220,219;
                                                (num_divides:num->num->bool)
                                                2
                                                (2 EXP (p:num) - 1 + 2) [243]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_ADD),4,3,9,12,11,241,240,239,238,237,236,235,234,233,232,231,230,229,228,227,226,225,224,223,222,221,220,219,242;
                                                2 <= (p:num)
                                                ==> ~((p:num) = 0) [244]
                                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),3,9,12,11,241,240,239,238,237,236,235,234,233,232,231,230,229,228,227,226,225,224,223,222,221,220,219;
                                                ~((p:num) = 0) [245]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "2 <= p")),4,3,9,12,11,241,240,239,238,237,236,235,234,233,232,231,230,229,228,227,226,225,224,223,222,221,220,219,244;
                                                ~(num_divides:num->num->bool)
                                                 2
                                                 (2 EXP (p:num) + 1) [246]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DIVIDES_2; EVEN_ADD; EVEN_EXP; ARITH]),4,3,9,12,11,241,240,239,238,237,236,235,234,233,232,231,230,229,228,227,226,225,224,223,222,221,220,219,245;
                                                (num_divides:num->num->bool)
                                                2
                                                (2 EXP (p:num) - 1 + 2)
                                                ==> (F:bool) [247]
                                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "~(n - 1 = 0) ==> n - 1 + 2 = n + 1")]),4,3,9,12,11,241,240,239,238,237,236,235,234,233,232,231,230,229,228,227,226,225,224,223,222,221,220,219,246;
                                              qed
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "2 divides (2 EXP p - 1) + 2") MP_TAC),4,3,9,12,11,241,240,239,238,237,236,235,234,233,232,231,230,229,228,227,226,225,224,223,222,221,220,219,243,247;
                                              (q:num) = 1 \/
                                              (q:num) = 2
                                              ==> (F:bool) [248]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN SUBST_ALL_TAC)),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,185,184,187,191,194,218;
                                              ((num_divides:num->num->bool)
                                               (q:num)
                                               2
                                               ==> (q:num) = 1 \/
                                                   (q:num) = 2)
                                              ==> (F:bool) [249]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,185,184,187,191,193,248;
                                              ~(!(x:num).
                                                    (num_divides:num->num->bool)
                                                    (x:num)
                                                    2
                                                    ==> (x:num) = 1 \/
                                                        (x:num) = 2) [250]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "q:num")))),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,185,184,187,191,249;
                                              (prime:num->bool) 2
                                              ==> (F:bool) [251]
                                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [prime; ARITH_EQ]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,185,184,187,191,250;
                                            qed
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC PRIME_2),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,185,184,187,191,251;
                                            ~(2 = (q':num) * (q:num)) [252]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC SYM)),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,185,184,187,190;
                                            ~((real_of_num:num->real)2 =
                                              (real_mul:real->real->real)
                                              ((real_of_num:num->real)
                                              (q':num))
                                              ((real_of_num:num->real)
                                              (q:num))) [253]
                                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_OF_NUM_MUL; REAL_OF_NUM_EQ]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,185,184,187,252;
                                          qed
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_NUM]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,185,184,187,253;
                                          ~((real_abs:real->real)
                                            ((real_of_num:num->real)2) =
                                            (real_mul:real->real->real)
                                            ((real_abs:real->real)
                                            (a:real))
                                            ((real_abs:real->real)
                                            ((real_of_num:num->real)
                                            (q:num)))) [254]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?q. abs a = &q") (CHOOSE_THEN SUBST1_TAC)),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,185,184,187,188,189;
                                          (real_abs:real->real)
                                          ((real_of_num:num->real)2) =
                                          (real_abs:real->real)
                                          ((real_mul:real->real->real)
                                           (a:real)
                                          ((real_of_num:num->real)
                                          (q:num)))
                                          ==> (F:bool) [255]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_MUL]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,185,184,187,254;
                                          ~((real_of_num:num->real)2 =
                                            (real_mul:real->real->real)
                                            (a:real)
                                            ((real_of_num:num->real)
                                            (q:num))) [256]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "abs")))),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,185,184,187,255;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_LZERO; REAL_ADD_RID]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,185,184,187,256;
                                        ~((b:real) =
                                          (real_of_num:num->real)0)
                                        ==> ~((real_of_num:num->real)2 =
                                              (real_mul:real->real->real)
                                              ((real_add:real->real->real)
                                               (a:real)
                                              ((real_mul:real->real->real)
                                               (b:real)
                                              ((sqrt:real->real)
                                              ((real_of_num:num->real)3))))
                                              ((real_of_num:num->real)
                                              (q:num))) [257]
                                        proof
                                          assume ~((b:real) =
                                                   (real_of_num:num->real)0) [258];
                                          (rational:real->bool)
                                          ((real_div:real->real->real)
                                           ((real_sub:real->real->real)
                                            ((real_of_num:num->real)2)
                                           ((real_mul:real->real->real)
                                            (a:real)
                                           ((real_of_num:num->real)
                                           (q:num))))
                                          ((real_mul:real->real->real)
                                           (b:real)
                                          ((real_of_num:num->real)
                                          (q:num)))) [259]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [RATIONAL_CLOSED; INTEGER_CLOSED]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,185,184,258;
                                          (rational:real->bool)
                                          ((sqrt:real->real)
                                          ((real_of_num:num->real)3)) =
                                          (rational:real->bool)
                                          ((real_div:real->real->real)
                                           ((real_sub:real->real->real)
                                            ((real_of_num:num->real)2)
                                           ((real_mul:real->real->real)
                                            (a:real)
                                           ((real_of_num:num->real)
                                           (q:num))))
                                          ((real_mul:real->real->real)
                                           (b:real)
                                          ((real_of_num:num->real)
                                          (q:num))))
                                          ==> (F:bool) [260]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [IRRATIONAL_SQRT_PRIME; PRIME_CONV (parse_term "prime 3")]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,185,184,258,259;
                                          ~((sqrt:real->real)
                                            ((real_of_num:num->real)3) =
                                            (real_div:real->real->real)
                                            ((real_sub:real->real->real)
                                             ((real_of_num:num->real)2)
                                            ((real_mul:real->real->real)
                                             (a:real)
                                            ((real_of_num:num->real)
                                            (q:num))))
                                            ((real_mul:real->real->real)
                                             (b:real)
                                            ((real_of_num:num->real)
                                            (q:num)))) [261]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "rational")))),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,185,184,258,260;
                                          (~((b:real) =
                                             (real_of_num:num->real)0)
                                           ==> (sqrt:real->real)
                                               ((real_of_num:num->real)3) =
                                               (real_div:real->real->real)
                                               ((real_sub:real->real->real)
                                                ((real_of_num:num->real)2)
                                               ((real_mul:real->real->real)
                                                (a:real)
                                               ((real_of_num:num->real)
                                               (q:num))))
                                               ((real_mul:real->real->real)
                                                (b:real)
                                               ((real_of_num:num->real)
                                               (q:num))))
                                          ==> (F:bool) [262]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,185,184,258,261;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC
     (MATCH_MP
        (REAL_FIELD
           (parse_term
              "&2 = (a + b * x) * q\n        ==> ~(b = &0) ==> x = (&2 - a * q) / (b * q)"))))),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,185,184,258,262;
                                        ~((real_of_num:num->real)2 =
                                          (real_mul:real->real->real)
                                          ((real_add:real->real->real)
                                           (a:real)
                                          ((real_mul:real->real->real)
                                           (b:real)
                                          ((sqrt:real->real)
                                          ((real_of_num:num->real)3))))
                                          ((real_of_num:num->real)
                                          (q:num))) [263]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "b = &0")),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,185,184,186,257;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "&1 - -- &1 = &2")]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,185,184,263;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,183;
                                    ~(?(a:real) (b:real).
                                          (integer:real->bool) (a:real) /\
                                          (integer:real->bool) (b:real) /\
                                          (real_sub:real->real->real)
                                          ((real_of_num:num->real)1)
                                          ((real_neg:real->real)
                                          ((real_of_num:num->real)1)) =
                                          (real_mul:real->real->real)
                                          ((real_add:real->real->real)
                                           (a:real)
                                          ((real_mul:real->real->real)
                                           (b:real)
                                          ((sqrt:real->real)
                                          ((real_of_num:num->real)3))))
                                          ((real_of_num:num->real)
                                          (q:num))) [264]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_EXISTS_THM]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,182;
                                    ~(equiv:real->real->bool)
                                     ((real_of_num:num->real)1)
                                     ((real_neg:real->real)
                                     ((real_of_num:num->real)1)) [265]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,264;
                                    ((real_of_num:num->real)1 ==
                                     (real_neg:real->real)
                                     ((real_of_num:num->real)1))
                                    (equiv:real->real->bool)
                                    ==> (F:bool) [266]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [cong]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,265;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(&1 == -- &1) (equiv)") MP_TAC),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,180,181,266;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "((&2 + sqrt (&3)) pow (2 EXP (p - 1)) == &1) (equiv)")
  ASSUME_TAC),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,175,174,178,179;
                                ~(?(i:num).
                                      (i:num) < (p:num) /\
                                      (k:num) = 2 EXP (i:num)) [267]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "i:num") STRIP_ASSUME_TAC)),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,173;
                                ~((?(i:num).
                                       (i:num) < (p:num) /\
                                       (k:num) = 2 EXP (i:num)) \/
                                  2 EXP (p:num) = 0) [268]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXP_EQ_0; ARITH_EQ]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,267;
                                ~((?(i:num).
                                       (i:num) < (p:num) /\
                                       (k:num) = 2 EXP (i:num)) \/
                                  (k:num) = 2 EXP (p:num)) [269]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "k <= p - 1 ==> (k = p <=> p = 0)")]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,268;
                                ~(?(i:num).
                                      (i:num) <= (p:num) /\
                                      (k:num) = 2 EXP (i:num)) [270]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_LT; RIGHT_OR_DISTRIB; EXISTS_OR_THM; UNWIND_THM2]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,269;
                                (num_divides:num->num->bool) (k:num)
                                (2 EXP (p:num))
                                ==> (F:bool) [271]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [DIVIDES_PRIMEPOW; PRIME_2]),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,270;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "k divides 2 EXP p") MP_TAC),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,171,170,169,172,271;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?k. 0 < k /\\ k <= 2 EXP p - 1 /\\\n        !n. ((&2 + sqrt(&3)) pow n == &1) equiv <=> k divides n")
  STRIP_ASSUME_TAC),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,142,167,168;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "((&2 + sqrt(&3)) pow (2 EXP p) == &1) equiv")
  ASSUME_TAC),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,121,140,141;
                        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "((&2 + sqrt(&3)) pow (2 EXP (p - 1)) == -- &1) equiv")
  ASSUME_TAC),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,92,119,120;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!x y. ((&2 + sqrt(&3)) * x == (&2 + sqrt(&3)) * y) equiv <=>\n          (x == y) equiv")
  ASSUME_TAC),4,3,9,12,11,16,15,14,18,20,22,29,35,40,54,90,91;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!k. ?a b. (&2 + sqrt(&3)) pow k = &a + &b * sqrt(&3)")
  STRIP_ASSUME_TAC),4,3,9,12,11,16,15,14,18,20,22,29,35,40,52,53;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!x y z:real. (x == y) equiv /\\ (y == z) equiv ==> (x == z) equiv")
  ASSUME_TAC),4,3,9,12,11,16,15,14,18,20,22,29,35,38,39;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!x y:real. (x == y) equiv <=> (y == x) equiv")
  ASSUME_TAC),4,3,9,12,11,16,15,14,18,20,22,29,33,34;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!x:real. (x == x) equiv") ASSUME_TAC),4,3,9,12,11,16,15,14,18,20,22,27,28;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC
  (parse_term
     "equiv =\n    \\x y. ?a b. integer a /\\ integer b /\\\n                x - y = (a + b * sqrt(&3)) * &q")),4,3,9,12,11,16,15,14,18,20,21;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP PRIME_IMP_NZ))),4,3,9,12,11,16,15,14,18,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP PRIME_GE_2))),4,3,9,12,11,16,15,14,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "q:num") STRIP_ASSUME_TAC)),4,3,9,12,11,13;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT
  (thenl_
     (then_ (MATCH_MP_TAC (TAUT (parse_term "p /\\ (p ==> q) ==> p /\\ q")))
        CONJ_TAC) [ASM_ARITH_TAC; DISCH_TAC])),4,3,9,10;
    ~(2 EXP (p:num) - 1 = 0) /\
    ~(2 EXP (p:num) - 1 = 1) /\
    ~(?(p':num).
    (prime:num->bool) (p':num) /\
    (num_divides:num->num->bool) (p':num) (2 EXP (p:num) - 1) /\
    (p':num) EXP 2 <= 2 EXP (p:num) - 1) [272]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "2 <= 2 EXP p - 1") ASSUME_TAC),4,3,7,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [PRIME_PRIME_FACTOR_SQRT]),4,3,272;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Actual evaluation of the LL sequence.                                     *)
(* ------------------------------------------------------------------------- *)

let ll_verbose = ref false;;

let LUCAS_LEHMER_RULE =
  let pth_base = Miz3_inline.prove
   (`llseq (2 EXP p - 1) 0 = 4 MOD (2 EXP p - 1)`,
    ("@binding:Examples/lucas_lehmer.ml:288:17:__miz3_local_13828:0", {miz|parameter p be num;
llseq (2 EXP p - 1) 0 = 4 MOD (2 EXP p - 1) by REWRITE_TAC [llseq];
|miz}))
  and pth_step = Miz3_inline.prove
   (`llseq (2 EXP p - 1) n = m
     ==> m * m + q = 2 EXP p * q + 2 + r /\ r < 2 EXP p - 1
         ==> llseq (2 EXP p - 1) (SUC n) = r`,
    ("@binding:Examples/lucas_lehmer.ml:291:17:__miz3_local_13926:0", {miz|parameter m q p n r be num;
llseq (2 EXP p - 1) n = m
==> m * m + q = 2 EXP p * q + 2 + r /\ r < 2 EXP p - 1
==> llseq (2 EXP p - 1) (SUC n) = r
proof
  llseq (2 EXP p - 1) n = m
  ==> m * m + q = 2 EXP p * q + 2 + r /\ r < 2 EXP p - 1
  ==> (llseq (2 EXP p - 1) n EXP 2 + 2 EXP p - 1 - 2) MOD (2 EXP p - 1) =
      r [sufficient]
  proof
    cases;
    suppose p = 0 [case_hyp];
      llseq (2 EXP 0 - 1) n = m
      ==> m * m + q = 2 EXP 0 * q + 2 + r /\ r < 2 EXP 0 - 1
      ==> (llseq (2 EXP 0 - 1) n EXP 2 + 2 EXP 0 - 1 - 2) MOD (2 EXP 0 - 1) =
          r [sufficient2] by (CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [LT]), case_hyp;
    qed by ASM_REWRITE_TAC [], case_hyp, sufficient2;
    suppose ~(p = 0) [case_hyp2];
      cases;
      suppose p = 1 [case_hyp3];
        llseq (2 EXP 1 - 1) n = m
        ==> m * m + q = 2 EXP 1 * q + 2 + r /\ r < 2 EXP 1 - 1
        ==> (llseq (2 EXP 1 - 1) n EXP 2 + 2 EXP 1 - 1 - 2) MOD (2 EXP 1 - 1) =
            r [sufficient3] by (CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC [MOD_1; ARITH_RULE `r < 1 <=> r = 0`]), case_hyp2, case_hyp3;
      qed by ASM_REWRITE_TAC [], case_hyp2, case_hyp3, sufficient3;
      suppose ~(p = 1) [case_hyp4];
        llseq (2 EXP p - 1) n = m
        ==> m * m + q = 2 EXP p * q + 2 + r /\ r < 2 EXP p - 1
        ==> (m EXP 2 + 2 EXP p - 1 - 2) MOD (2 EXP p - 1) = r [sufficient4]
        proof
          assume llseq (2 EXP p - 1) n = m [hyp];
          assume m * m + q = 2 EXP p * q + 2 + r /\ r < 2 EXP p - 1 [hyp2];
          exists q.
              m EXP 2 + 2 EXP p - 1 - 2 = q * (2 EXP p - 1) + r /\
              r < 2 EXP p - 1 [sufficient5]
          proof
            take q + 1;
            exists p'.
                (m * m + p') + 2 EXP p - 1 - 2 = p' + (q + 1) * (2 EXP p - 1) + r [sufficient7]
            proof
              take q;
              (2 EXP p * q + 2 + r) + 2 EXP p - 1 + q =
              q + q * 2 EXP p + 2 EXP p - 1 + r + 2 /\
              (if 2 = 0 then 2 = 0 ==> p = 0 else 2 = 1 \/ 2 <= p) /\
              (q = 0 \/ ~(2 = 0 /\ ~(p = 0))) [sufficient10] by (CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC), case_hyp2, case_hyp4, hyp, hyp2;
              (2 EXP p * q + 2 + r) + 2 EXP p - 1 + q =
              q + q * 2 EXP p + 2 EXP p - 1 + r + 2 /\
              2 EXP 2 <= 2 EXP p /\
              q * 1 <= q * 2 EXP p [sufficient9] by REWRITE_TAC
                [LE_MULT_LCANCEL;
                LE_EXP;
                EXP_EQ_0;
                ARITH_RULE `1 <= n <=> ~(n = 0)`], sufficient10;
              (2 EXP p * q + 2 + r) + 2 EXP p - 1 - 2 =
              q + (q * 2 EXP p - q + 2 EXP p - 1) + r [sufficient8] by MATCH_MP_TAC
                (ARITH_RULE
                   `x + y - 1 + w = u + v + z + r + 2 /\ 2 EXP 2 <= y /\ w * 1 <= v
                    ==> x + y - 1 - 2 = u + (v - w + z) + r`), sufficient9;
            qed by ASM_REWRITE_TAC [RIGHT_ADD_DISTRIB; LEFT_SUB_DISTRIB; MULT_CLAUSES], case_hyp2, case_hyp4, hyp, hyp2, sufficient8;
            m * m + 2 EXP p - 1 - 2 = (q + 1) * (2 EXP p - 1) + r [sufficient6] by MATCH_MP_TAC
              (ARITH_RULE `!p:num. (x + p) + y = p + z ==> x + y = z`), sufficient7;
          qed by ASM_REWRITE_TAC [EXP_2], case_hyp2, case_hyp4, hyp, hyp2, sufficient6;
        qed by MATCH_MP_TAC MOD_UNIQ, sufficient5;
      qed by SIMP_TAC [MOD_1; ARITH_RULE `r < 1 <=> r = 0`], case_hyp2, case_hyp4, sufficient4;
    end;
  end;
qed by REWRITE_TAC [llseq], sufficient;
|miz}))
  and pconv_tt = GEN_REWRITE_CONV I [TAUT `T /\ T <=> T`]
  and p_tm = `p:num` and n_tm = `n:num` and m_tm = `m:num`
  and q_tm = `q:num` and r_tm = `r:num` in
  let ariconv =
    let BINOP2_CONV conv1 conv2 = COMB2_CONV (RAND_CONV conv1) conv2 in
    (BINOP2_CONV (BINOP2_CONV (LAND_CONV NUM_MULT_CONV THENC NUM_ADD_CONV)
                             (BINOP2_CONV NUM_MULT_CONV NUM_ADD_CONV THENC
                              NUM_ADD_CONV) THENC
                            NUM_EQ_CONV)
                 NUM_LT_CONV THENC pconv_tt) in
  fun p ->
    let th_base = CONV_RULE(RAND_CONV NUM_REDUCE_CONV)
     (INST [mk_small_numeral p,p_tm] pth_base)
    and th_step =  CONV_RULE(RAND_CONV(LAND_CONV NUM_REDUCE_CONV))
     (INST [mk_small_numeral p,p_tm] pth_step)
    and pp1 = pow2 p -/ num 1 in
    let rec lucas_lehmer k =
      if k = 0 then th_base,dest_numeral(rand(concl th_base)) else
      let th1,mval = lucas_lehmer (k - 1) in
      let gofer() =
        let mtm = rand(concl th1) in
        let yval = power_num mval (num 2) in
        let qval = quo_num yval pp1 and rval = mod_num yval pp1 -/ num 2 in
        let th3 = INST [mk_small_numeral(k - 1),n_tm; mtm,m_tm;
                        mk_numeral qval,q_tm; mk_numeral rval,r_tm] th_step in
        let th4 = MP th3 th1 in
        let th5 = MP th4 (EQT_ELIM(ariconv(lhand(concl th4)))) in
        CONV_RULE (LAND_CONV(RAND_CONV NUM_SUC_CONV)) th5,rval in
      if !ll_verbose then
       (Format.print_string("Iteration "^string_of_int k^" of "^
                            string_of_int(p-2));
        Format.print_newline();
        time gofer())
      else gofer() in
    let th1,y = lucas_lehmer (p - 2) in
    if y <>/ num 0 then failwith "LUCAS_LEHMER_RULE: not a prime" else
    let th2 = SPEC(mk_small_numeral p) LUCAS_LEHMER in
    let th3 = CONV_RULE
     (LAND_CONV(RAND_CONV(LAND_CONV
       (RAND_CONV NUM_SUB_CONV THENC K th1)))) th2 in
    MP th3 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th3))));;

(* ------------------------------------------------------------------------- *)
(* Time a few small examples.                                                *)
(* ------------------------------------------------------------------------- *)

ll_verbose := false;;

(Miz3_inline.theorem "@binding:Examples/lucas_lehmer.ml:360:0:__miz3_expression_360_0:0" {miz|(prime:num->bool) (2 EXP 3 - 1) [1] by ACCEPT_TAC (time LUCAS_LEHMER_RULE 3);
|miz});;
(Miz3_inline.theorem "@binding:Examples/lucas_lehmer.ml:361:0:__miz3_expression_361_0:0" {miz|(prime:num->bool) (2 EXP 5 - 1) [1] by ACCEPT_TAC (time LUCAS_LEHMER_RULE 5);
|miz});;
(Miz3_inline.theorem "@binding:Examples/lucas_lehmer.ml:362:0:__miz3_expression_362_0:0" {miz|(prime:num->bool) (2 EXP 7 - 1) [1] by ACCEPT_TAC (time LUCAS_LEHMER_RULE 7);
|miz});;
(Miz3_inline.theorem "@binding:Examples/lucas_lehmer.ml:363:0:__miz3_expression_363_0:0" {miz|(prime:num->bool) (2 EXP 13 - 1) [1] by ACCEPT_TAC (time LUCAS_LEHMER_RULE 13);
|miz});;
(Miz3_inline.theorem "@binding:Examples/lucas_lehmer.ml:364:0:__miz3_expression_364_0:0" {miz|(prime:num->bool) (2 EXP 17 - 1) [1] by ACCEPT_TAC (time LUCAS_LEHMER_RULE 17);
|miz});;
(Miz3_inline.theorem "@binding:Examples/lucas_lehmer.ml:365:0:__miz3_expression_365_0:0" {miz|(prime:num->bool) (2 EXP 19 - 1) [1] by ACCEPT_TAC (time LUCAS_LEHMER_RULE 19);
|miz});;
(Miz3_inline.theorem "@binding:Examples/lucas_lehmer.ml:366:0:__miz3_expression_366_0:0" {miz|(prime:num->bool) (2 EXP 31 - 1) [1] by ACCEPT_TAC (time LUCAS_LEHMER_RULE 31);
|miz});;
(Miz3_inline.theorem "@binding:Examples/lucas_lehmer.ml:367:0:__miz3_expression_367_0:0" {miz|(prime:num->bool) (2 EXP 61 - 1) [1] by ACCEPT_TAC (time LUCAS_LEHMER_RULE 61);
|miz});;
(Miz3_inline.theorem "@binding:Examples/lucas_lehmer.ml:368:0:__miz3_expression_368_0:0" {miz|(prime:num->bool) (2 EXP 89 - 1) [1] by ACCEPT_TAC (time LUCAS_LEHMER_RULE 89);
|miz});;
(Miz3_inline.theorem "@binding:Examples/lucas_lehmer.ml:369:0:__miz3_expression_369_0:0" {miz|(prime:num->bool) (2 EXP 107 - 1) [1] by ACCEPT_TAC (time LUCAS_LEHMER_RULE 107);
|miz});;
(Miz3_inline.theorem "@binding:Examples/lucas_lehmer.ml:370:0:__miz3_expression_370_0:0" {miz|(prime:num->bool) (2 EXP 127 - 1) [1] by ACCEPT_TAC (time LUCAS_LEHMER_RULE 127);
|miz});;
(Miz3_inline.theorem "@binding:Examples/lucas_lehmer.ml:371:0:__miz3_expression_371_0:0" {miz|(prime:num->bool) (2 EXP 521 - 1) [1] by ACCEPT_TAC (time LUCAS_LEHMER_RULE 521);
|miz});;
(Miz3_inline.theorem "@binding:Examples/lucas_lehmer.ml:372:0:__miz3_expression_372_0:0" {miz|(prime:num->bool) (2 EXP 607 - 1) [1] by ACCEPT_TAC (time LUCAS_LEHMER_RULE 607);
|miz});;

(* ------------------------------------------------------------------------- *)
(* These take a while, so they're commented out here.                        *)
(* ------------------------------------------------------------------------- *)

(***

ll_verbose := true;;

time LUCAS_LEHMER_RULE 1279;;
time LUCAS_LEHMER_RULE 2203;;
time LUCAS_LEHMER_RULE 2281;;
time LUCAS_LEHMER_RULE 3217;;
time LUCAS_LEHMER_RULE 4253;;
time LUCAS_LEHMER_RULE 4423;;
time LUCAS_LEHMER_RULE 9689;;
time LUCAS_LEHMER_RULE 9941;;
time LUCAS_LEHMER_RULE 11213;;
time LUCAS_LEHMER_RULE 19937;;
time LUCAS_LEHMER_RULE 21701;;
time LUCAS_LEHMER_RULE 23209;;
time LUCAS_LEHMER_RULE 44497;;
time LUCAS_LEHMER_RULE 86243;;
time LUCAS_LEHMER_RULE 110503;;
time LUCAS_LEHMER_RULE 132049;;
time LUCAS_LEHMER_RULE 216091;;
time LUCAS_LEHMER_RULE 756839;;
time LUCAS_LEHMER_RULE 859433;;
time LUCAS_LEHMER_RULE 1257787;;
time LUCAS_LEHMER_RULE 1398269;;
time LUCAS_LEHMER_RULE 2976221;;
time LUCAS_LEHMER_RULE 3021377;;
time LUCAS_LEHMER_RULE 6972593;;
time LUCAS_LEHMER_RULE 13466917;;
time LUCAS_LEHMER_RULE 20996011;;
time LUCAS_LEHMER_RULE 24036583;;
time LUCAS_LEHMER_RULE 25964951;;
time LUCAS_LEHMER_RULE 30402457;;

****)

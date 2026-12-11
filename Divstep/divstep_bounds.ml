(* ========================================================================= *)
(* Termination bounds for the Bernstein-Yang "divstep" iteration.            *)
(*            https://gcd.cr.yp.to/safegcd-20190413.pdf                      *)
(* ========================================================================= *)

needs "Library/floor.ml";;
needs "Divstep/divstep.ml";;
needs "Divstep/idivstep.ml";;
needs "Divstep/hull_light.ml";;

(* ------------------------------------------------------------------------- *)
(* A couple of trivial lemmas about starting divstep with d = 1/2.           *)
(* ------------------------------------------------------------------------- *)

let INTEGER_DIVSTEP_DELTA = Miz3_inline.prove
 (`!f g n. integer(FST(ITER n divstep (&1 / &2,f,g)) - &1 / &2)`,
  ("@binding:Divstep/divstep_bounds.ml:15:4:INTEGER_DIVSTEP_DELTA:0", {miz|!(f:int) (g:int) (n:num).
    (integer:real->bool)
    ((real_sub:real->real->real)
     ((FST:real#int#int->real)
     ((ITER:num->(real#int#int->real#int#int)->real#int#int->real#int#int)
      (n:num)
      (divstep:real#int#int->real#int#int)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2),
      (f:int),
      (g:int))))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))) [1]
proof
  let f be int;
  !(g:int) (n:num).
      (integer:real->bool)
      ((real_sub:real->real->real)
       ((FST:real#int#int->real)
       ((ITER:num->(real#int#int->real#int#int)->real#int#int->real#int#int)
        (n:num)
        (divstep:real#int#int->real#int#int)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2),
        (f:int),
        (g:int))))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))) [2]
  proof
    let g be int;
    (integer:real->bool)
    ((real_sub:real->real->real)
     ((FST:real#int#int->real)
     ((ITER:num->(real#int#int->real#int#int)->real#int#int->real#int#int)
      0
      (divstep:real#int#int->real#int#int)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2),
      (f:int),
      (g:int))))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)2))) [3]
      by ASM_REWRITE_TAC [ITER; REAL_SUB_REFL; INTEGER_CLOSED];
    !(n:num).
        (integer:real->bool)
        ((real_sub:real->real->real)
         ((FST:real#int#int->real)
         ((ITER:num->(real#int#int->real#int#int)->real#int#int->real#int#int)
          (n:num)
          (divstep:real#int#int->real#int#int)
         ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2),
          (f:int),
          (g:int))))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2)))
        ==> (integer:real->bool)
            ((real_sub:real->real->real)
             ((FST:real#int#int->real)
             ((ITER:num->(real#int#int->real#int#int)->real#int#int->real#int#int)
              ((SUC:num->num) (n:num))
              (divstep:real#int#int->real#int#int)
             ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2),
              (f:int),
              (g:int))))
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2))) [4]
    proof
      let n be num;
      assume (integer:real->bool)
             ((real_sub:real->real->real)
              ((FST:real#int#int->real)
              ((ITER:num->(real#int#int->real#int#int)->real#int#int->real#int#int)
               (n:num)
               (divstep:real#int#int->real#int#int)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)2),
               (f:int),
               (g:int))))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)2))) [5];
      !(p1:real) (p2:int) (p1':int).
          (integer:real->bool)
          ((real_sub:real->real->real) (p1:real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2)))
          ==> (integer:real->bool)
              ((real_sub:real->real->real)
               ((FST:real#int#int->real)
               (if (real_gt:real->real->bool) (p1:real)
                   ((real_of_num:num->real)0) /\
                   (p2:int) rem (int_of_num:num->int)2 =
                   (int_of_num:num->int)1
                then (real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                     (p1:real),
                     (p2:int),
                     (int_sub:int->int->int) (p2:int) (p1':int) div
                     (int_of_num:num->int)2
                else (real_add:real->real->real)
                     ((real_of_num:num->real)1)
                     (p1:real),
                     (p1':int),
                     (int_add:int->int->int) (p2:int)
                     ((int_mul:int->int->int)
                      ((p2:int) rem (int_of_num:num->int)2)
                     (p1':int)) div
                     (int_of_num:num->int)2))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2))) [6]
      proof
        let p1 be real;
        let p2 p1' be int;
        (real_gt:real->real->bool) (p1:real) ((real_of_num:num->real)0) /\
        (p2:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1
        ==> (integer:real->bool)
            ((real_sub:real->real->real) (p1:real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2)))
        ==> (integer:real->bool)
            ((real_sub:real->real->real)
             ((FST:real#int#int->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)1)
              (p1:real),
              (p2:int),
              (int_sub:int->int->int) (p2:int) (p1':int) div
              (int_of_num:num->int)2))
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2))) [7]
        proof
          assume (real_gt:real->real->bool) (p1:real)
                 ((real_of_num:num->real)0) /\
                 (p2:int) rem (int_of_num:num->int)2 =
                 (int_of_num:num->int)1 [8];
          (integer:real->bool)
          ((real_sub:real->real->real) (p1:real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2)))
          ==> (integer:real->bool)
              ((real_neg:real->real)
              ((real_sub:real->real->real) (p1:real)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2)))) [9]
            by MIZ3_HOL_CONTEXT [""] (MESON_TAC [INTEGER_CLOSED]),8;
          (integer:real->bool)
          ((real_sub:real->real->real) (p1:real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2)))
          ==> (integer:real->bool)
              ((real_sub:real->real->real)
               ((real_sub:real->real->real) ((real_of_num:num->real)1)
               (p1:real))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2))) [10]
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "&1 - x - &1 / &2 = --(x - &1 / &2)")]),8,9;
        qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),8,10;
        ~((real_gt:real->real->bool) (p1:real)
          ((real_of_num:num->real)0) /\
          (p2:int) rem (int_of_num:num->int)2 = (int_of_num:num->int)1)
        ==> (integer:real->bool)
            ((real_sub:real->real->real) (p1:real)
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2)))
        ==> (integer:real->bool)
            ((real_sub:real->real->real)
             ((FST:real#int#int->real)
             ((real_add:real->real->real) ((real_of_num:num->real)1)
              (p1:real),
              (p1':int),
              (int_add:int->int->int) (p2:int)
              ((int_mul:int->int->int)
               ((p2:int) rem (int_of_num:num->int)2)
              (p1':int)) div
              (int_of_num:num->int)2))
            ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2))) [11]
        proof
          assume ~((real_gt:real->real->bool) (p1:real)
                 ((real_of_num:num->real)0) /\
                 (p2:int) rem (int_of_num:num->int)2 =
                 (int_of_num:num->int)1) [12];
          (integer:real->bool)
          ((real_sub:real->real->real) (p1:real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2)))
          ==> (integer:real->bool)
              ((real_add:real->real->real) ((real_of_num:num->real)1)
              ((real_sub:real->real->real) (p1:real)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2)))) [13]
            by MIZ3_HOL_CONTEXT [""] (MESON_TAC [INTEGER_CLOSED]),12;
          (integer:real->bool)
          ((real_sub:real->real->real) (p1:real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2)))
          ==> (integer:real->bool)
              ((real_sub:real->real->real)
               ((real_add:real->real->real) ((real_of_num:num->real)1)
               (p1:real))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2))) [14]
            by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "(&1 + x) - &1 / &2 = &1 + (x - &1 / &2)")]),12,13;
        qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),12,14;
      qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),7,11;
      !(p1:real) (p1':int) (p2:int).
          (integer:real->bool)
          ((real_sub:real->real->real) (p1:real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2)))
          ==> (integer:real->bool)
              ((real_sub:real->real->real)
               ((FST:real#int#int->real)
               (if (real_gt:real->real->bool) (p1:real)
                   ((real_of_num:num->real)0) /\
                   (p2:int) rem (int_of_num:num->int)2 =
                   (int_of_num:num->int)1
                then (real_sub:real->real->real)
                     ((real_of_num:num->real)1)
                     (p1:real),
                     (p2:int),
                     (int_sub:int->int->int) (p2:int) (p1':int) div
                     (int_of_num:num->int)2
                else (real_add:real->real->real)
                     ((real_of_num:num->real)1)
                     (p1:real),
                     (p1':int),
                     (int_add:int->int->int) (p2:int)
                     ((int_mul:int->int->int)
                      ((p2:int) rem (int_of_num:num->int)2)
                     (p1':int)) div
                     (int_of_num:num->int)2))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2))) [15]
        by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),6;
      !(t:real#int#int).
          (integer:real->bool)
          ((real_sub:real->real->real)
           ((FST:real#int#int->real) (t:real#int#int))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2)))
          ==> (integer:real->bool)
              ((real_sub:real->real->real)
               ((FST:real#int#int->real)
               ((divstep:real#int#int->real#int#int) (t:real#int#int)))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2))) [16]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [divstep; FORALL_PAIR_THM]),15;
      (integer:real->bool)
      ((real_sub:real->real->real)
       ((FST:real#int#int->real)
       ((ITER:num->(real#int#int->real#int#int)->real#int#int->real#int#int)
        (n:num)
        (divstep:real#int#int->real#int#int)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2),
        (f:int),
        (g:int))))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2)))
      ==> (integer:real->bool)
          ((real_sub:real->real->real)
           ((FST:real#int#int->real)
           ((divstep:real#int#int->real#int#int)
           ((ITER:num->(real#int#int->real#int#int)->real#int#int->real#int#int)
            (n:num)
            (divstep:real#int#int->real#int#int)
           ((real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)2),
            (f:int),
            (g:int)))))
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2))) [17] by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC
  ((parse_term "ITER n divstep (&1 / &2,f,g)"),
    (parse_term "t:real#int#int"))),16;
      (integer:real->bool)
      ((real_sub:real->real->real)
       ((FST:real#int#int->real)
       ((divstep:real#int#int->real#int#int)
       ((ITER:num->(real#int#int->real#int#int)->real#int#int->real#int#int)
        (n:num)
        (divstep:real#int#int->real#int#int)
       ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_of_num:num->real)2),
        (f:int),
        (g:int)))))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),5,17;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [ITER; REAL_SUB_REFL; INTEGER_CLOSED]),5,18;
  qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let ITER_DIVSTEP_ODD_ALT = Miz3_inline.prove
 (`!f g n.
        f rem &2 = &1
        ==> FST(SND(ITER n divstep (&1 / &2,f,g))) rem &2 = &1`,
  ("@binding:Divstep/divstep_bounds.ml:27:4:ITER_DIVSTEP_ODD_ALT:0", {miz|forall f g n.
    f rem &2 = &1
    ==> FST (SND (ITER n divstep (&1 / &2,f,g))) rem &2 = &1
proof
  let f g be int;
  let n be num;
  assume f rem &2 = &1 [hyp];
  exists n' d f' g' d' g''.
      f' rem &2 = &1 /\
      ITER n' divstep (d,f',g') =
      d',FST (SND (ITER n divstep (&1 / &2,f,g))),g'' [sufficient] by ASM_MESON_TAC [PAIR], hyp;
qed by MATCH_MP_TAC ITER_DIVSTEP_ODD, sufficient;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Instantiate and tweak the bounds theorem.                                 *)
(* ------------------------------------------------------------------------- *)

let DIVSTEP_ENDTOEND_BITS_SIMPLE = prove
 (`!f g b n.
        &0 <= g /\ g <= f /\ f <= &2 pow b /\ f rem &2 = &1 /\
        9437 * b + 1 <= 4096 * n
        ==> SND(SND(ITER n divstep (&1 / &2,f,g))) = &0`,
  REWRITE_TAC[GSYM divsteps_s] THEN REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [GSYM ITER_DIVSTEP_BOUND_ALT] THEN
  MP_TAC(ISPECL
   [`\n. int_of_real(FST (ITER n divstep (&1 / &2,f,g)) - &1 / &2)`;
    `\n. real_of_int(FST (SND(ITER n divstep (&1 / &2,f,g))))`;
    `\n. real_of_int(SND (SND(ITER n divstep (&1 / &2,f,g))))`;
    `b:num`; `n:num`]
   endtoend_bits_simple) THEN
  REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES; IMP_IMP; GSYM CONJ_ASSOC] THEN
  SIMP_TAC[REAL_OF_INT_OF_REAL; INTEGER_DIVSTEP_DELTA] THEN
  REWRITE_TAC[INTEGER_REAL_OF_INT] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[ITER; REAL_SUB_0] THEN REWRITE_TAC[REAL_OF_INT_CLAUSES] THEN
  REWRITE_TAC[int_of_num_th; GSYM int_eq] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REWRITE_TAC[INT_OF_NUM_LT] THEN
  X_GEN_TAC `m:num` THEN REWRITE_TAC[ITER; GSYM ADD1] THEN
  MP_TAC(SPECL [`f:int`; `g:int`; `m:num`] INTEGER_DIVSTEP_DELTA) THEN
  MP_TAC(SPECL [`f:int`; `g:int`; `m:num`] ITER_DIVSTEP_ODD_ALT) THEN
  SPEC_TAC(`ITER m divstep (&1 / &2,f,g)`,`t:real#int#int`) THEN
  ASM_REWRITE_TAC[divstep; FORALL_PAIR_THM] THEN POP_ASSUM_LIST(K ALL_TAC) THEN
  MAP_EVERY X_GEN_TAC [`delta:real`; `f:int`; `g:int`] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `delta - &1 / &2 < &0 <=> ~(delta > &0)` SUBST1_TAC THENL
   [EQ_TAC THENL [ASM_SIMP_TAC[REAL_LT_INTEGERS; INTEGER_CLOSED]; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISJ_CASES_TAC(SPEC `g:int` INT_REM_2_CASES) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[COND_SWAP] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[INT_MUL_LID; INT_MUL_LZERO; INT_ADD_RID] THENL
   [DISJ1_TAC; DISJ1_TAC; DISJ2_TAC; DISJ2_TAC] THEN
  (CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC]) THEN
  REWRITE_TAC[REAL_ARITH `x = y / &2 <=> &2 * x = y`] THEN
  REWRITE_TAC[REAL_OF_INT_CLAUSES] THEN
  REWRITE_TAC[INT_MUL_DIV_EQ; INT_2_DIVIDES_ADD; INT_2_DIVIDES_SUB] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_REM_2_DIVIDES]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Overall result for the integer-scaled version starting at 1.              *)
(* ------------------------------------------------------------------------- *)

let IDIVSTEP_ENDTOEND_BITS_SIMPLE = Miz3_inline.prove
 (`!f g b n.
        &0 <= g /\ g <= f /\ f <= &2 pow b /\ f rem &2 = &1 /\
        9437 * b + 1 <= 4096 * n
        ==> divstep_g n (&1,f,g) = &0 /\
            abs(divstep_f n (&1,f,g)) = gcd(f,g)`,
  ("@binding:Divstep/divstep_bounds.ml:84:4:IDIVSTEP_ENDTOEND_BITS_SIMPLE:0", {miz|!f g b n. (&0 <= g /\
g <= f /\
f <= &2 pow b /\
f rem &2 = &1 /\
9437 * b + 1 <= 4096 * n
==> divstep_g n (&1,f,g) = &0 /\ abs (divstep_f n (&1,f,g)) = gcd (f,g))
proof
  let f g be int;
  let b n be num;
  assume &0 <= g /\
  g <= f /\
  f <= &2 pow b /\
  f rem &2 = &1 /\
  9437 * b + 1 <= 4096 * n [hyp];
  divstep_g n (&1,f,g) = &0 /\
  (divstep_g n (&1,f,g) = &0 ==> abs (divstep_f n (&1,f,g)) = gcd (f,g)) [sufficient]
  proof
    thus divstep_g n (&1,f,g) = &0
    proof
      SND (SND (ITER n divstep (&1 / &2,f,g))) = &0 [fact] by MATCH_MP DIVSTEP_ENDTOEND_BITS_SIMPLE, hyp;
      SND (SND (ITER n divstep (&1 / &2,f,g))) = &0
      ==> divstep_g n (&1,f,g) = &0 [sufficient2] by REWRITE_TAC [ITER_DIVSTEP_INTEGER];
    qed by MATCH_MP_TAC, sufficient2, fact;
    thus divstep_g n (&1,f,g) = &0 ==> abs (divstep_f n (&1,f,g)) = gcd (f,g) by ASM_MESON_TAC [DIVSTEP_FG_GCD; INT_GCD_0], hyp;
  end;
qed by MATCH_MP_TAC (TAUT `p /\ (p ==> q) ==> p /\ q`), sufficient;
|miz}));;

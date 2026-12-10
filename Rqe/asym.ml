override_interface ("-->",`(tends_num_real)`);;
prioritize_real();;

(* ---------------------------------------------------------------------- *)
(*  properites of num sequences                                           *)
(* ---------------------------------------------------------------------- *)

let LIM_INV_1N = prove_by_refinement(
  `(\n. &1 / &n) --> &0`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:8:4:LIM_INV_1N:0", {miz|(\n. &1 / &n) --> &0
proof
  forall e. &0 < e ==> (exists N. forall n. N <= n ==> abs (&1 / &n) < e) [sufficient]
  proof
    let e be real;
    assume &0 < e [hyp];
    (exists n. &2 / e <= &n)
    ==> (exists N. forall n. N <= n ==> abs (&1 / &n) < e) [sufficient2]
    proof
      assume exists n. &2 / e <= &n [given];
      consider n such that &2 / e <= &n [given_fact] by MESON_TAC, given;
      take n;
      let n' be num;
      assume n <= n' [hyp2];
      &0 < &2 / e [first] by ASM_MESON_TAC [REAL_LT_RDIV_0; REAL_ARITH (parse_term "&0 < &2")], hyp, given_fact, hyp2;
      &0 < &2 / e ==> abs (&1 / &n') < e [second]
      proof
        assume &0 < &2 / e [hyp3];
        &0 < &n [first2] by ASM_MESON_TAC [REAL_LTE_TRANS; REAL_LE], hyp, given_fact, hyp2, hyp3;
        &0 < &n ==> abs (&1 / &n') < e [second2]
        proof
          assume &0 < &n [hyp4];
          &0 < &n' [first3] by ASM_MESON_TAC [REAL_LTE_TRANS; REAL_LE], hyp, given_fact, hyp2, hyp3, hyp4;
          &0 < &n' ==> abs (&1 / &n') < e [second3]
          proof
            assume &0 < &n' [hyp5];
            ~(&n' = &0) [first4] by ASM_MESON_TAC [REAL_LT_IMP_NZ], hyp, given_fact, hyp2, hyp3, hyp4, hyp5;
            ~(&n' = &0) ==> abs (&1 / &n') < e [second4]
            proof
              assume ~(&n' = &0) [hyp6];
              abs (&1) / abs (&n') < e [sufficient3]
              proof
                &1 / &n' < e [sufficient4]
                proof
                  &1 < e * &n' [sufficient5]
                  proof
                    &2 <= e * &n [first5] by ASM_MESON_TAC [REAL_LE_LDIV_EQ; REAL_MUL_SYM], hyp, given_fact, hyp2, hyp3, hyp4, hyp5, hyp6;
                    &2 <= e * &n ==> &1 < e * &n' [second5]
                    proof
                      assume &2 <= e * &n [hyp7];
                      e * &n <= e * &n' [first6]
                      proof
                        &0 <= e /\ &n <= &n' [sufficient6] by ASM_MESON_TAC [REAL_LT_LE; REAL_LE], hyp, given_fact, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7;
                      qed by MATCH_MP_TAC REAL_LE_LMUL, sufficient6;
                      e * &n <= e * &n' ==> &1 < e * &n' [second6]
                      proof
                        assume e * &n <= e * &n' [hyp8];
                      qed by ASM_MESON_TAC
                        [REAL_LTE_TRANS; REAL_LE_TRANS; REAL_ARITH (parse_term "&1 < &2")], hyp, given_fact, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, hyp8;
                    qed by CLAIM (parse_term "e * &n <= e * &n'"), hyp, given_fact, hyp2, hyp3, hyp4, hyp5, hyp6, hyp7, first6, second6;
                  qed by CLAIM (parse_term "&2 <= e * &n"), hyp, given_fact, hyp2, hyp3, hyp4, hyp5, hyp6, first5, second5;
                qed by ASM_SIMP_TAC [REAL_LT_LDIV_EQ], hyp, given_fact, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient5;
              qed by REWRITE_TAC [REAL_ABS_NUM], sufficient4;
            qed by ASM_SIMP_TAC [ABS_DIV], hyp, given_fact, hyp2, hyp3, hyp4, hyp5, hyp6, sufficient3;
          qed by CLAIM (parse_term "~(&n' = &0)"), hyp, given_fact, hyp2, hyp3, hyp4, hyp5, first4, second4;
        qed by CLAIM (parse_term "&0 < &n'"), hyp, given_fact, hyp2, hyp3, hyp4, first3, second3;
      qed by CLAIM (parse_term "&0 < &n"), hyp, given_fact, hyp2, hyp3, first2, second2;
    qed by CLAIM (parse_term "&0 < &2 / e"), hyp, given_fact, hyp2, first, second;
  qed by MP_TAC (ISPEC (parse_term "&2 / e") REAL_ARCH_SIMPLE), hyp, sufficient2;
qed by REWRITE_TAC
  [SEQ; real_sub; REAL_ADD_RID; REAL_NEG_0; real_gt; real_ge; GT; GE], sufficient;
|miz}))]);;

(* }}} *)

let LIM_INV_CONST = prove_by_refinement(
  `!c. (\n. c / &n) --> &0`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:46:4:LIM_INV_CONST:0", {miz|forall c. (\n. c / &n) --> &0
proof
  forall c. (\n. c * &1 / &n) --> &0 [sufficient]
  proof
    let c be real;
    (\n. c * &1 / &n) --> c * &0 [sufficient2]
    proof
      (\n. c) --> c /\ (\n. &1 / &n) --> &0 [sufficient3]
      proof
        thus (\n. c) --> c by MATCH_ACCEPT_TAC SEQ_CONST;
        thus (\n. &1 / &n) --> &0 by MATCH_ACCEPT_TAC LIM_INV_1N;
      end;
    qed by MATCH_MP_TAC SEQ_MUL, sufficient3;
  qed by CONV_TAC
    (RAND_CONV (ONCE_REWRITE_CONV [REAL_ARITH (parse_term "&0 = c * &0")])), sufficient2;
qed by ONCE_REWRITE_TAC [REAL_ARITH (parse_term "c / &n = c * &1 / &n")], sufficient;
|miz}))]);;

(* }}} *)

let LIM_INV_1NP = prove_by_refinement(
  `!c k. 0 < k ==> (\n. c / &n pow k) --> &0`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:60:4:LIM_INV_1NP:0", {miz|forall c k. 0 < k ==> (\n. c / &n pow k) --> &0
proof
  let c be real;
  0 < 0 ==> (\n. c / &n pow 0) --> &0 [base] by REWRITE_TAC [ARITH_RULE (parse_term "~(0 < 0)")];
  now [step]
    let k be num;
    assume 0 < k ==> (\n. c / &n pow k) --> &0 [hyp];
    thus 0 < SUC k ==> (\n. c / &n pow SUC k) --> &0
    proof
      0 < SUC k ==> (\n. &1 / &n * c / &n pow k) --> &0 [sufficient]
      proof
        assume 0 < SUC k [hyp2];
        cases;
        suppose k = 0 [case_hyp];
        qed by (ASM_REWRITE_TAC [real_pow; GSYM REAL_DIV_DISTRIB_R; REAL_MUL_RID] THEN MATCH_ACCEPT_TAC LIM_INV_CONST), hyp, hyp2, case_hyp;
        suppose ~(k = 0) [case_hyp2];
          (\n. c / &n pow k) --> &0 [first]
          proof
            0 < k [sufficient2] by (EVERY_ASSUM MP_TAC THEN ARITH_TAC), hyp, hyp2, case_hyp2;
          qed by FIRST_ASSUM MATCH_MP_TAC, hyp, hyp2, case_hyp2, sufficient2;
          (\n. c / &n pow k) --> &0 ==> (\n. &1 / &n * c / &n pow k) --> &0 [second]
          proof
            assume (\n. c / &n pow k) --> &0 [hyp3];
            (\n. &1 / &n * c / &n pow k) --> &0 * &0 [sufficient3]
            proof
              (\n. &1 / &n) --> &0 /\ (\n. c / &n pow k) --> &0 [sufficient4]
              proof
                thus (\n. &1 / &n) --> &0 by MATCH_ACCEPT_TAC LIM_INV_1N, hyp, hyp2, case_hyp2, hyp3;
                thus (\n. c / &n pow k) --> &0 by FIRST_ASSUM MATCH_ACCEPT_TAC, hyp, hyp2, case_hyp2, hyp3;
              end;
            qed by MATCH_MP_TAC SEQ_MUL, sufficient4;
          qed by ONCE_REWRITE_TAC [REAL_ARITH (parse_term "&0 = &0 * &0")], hyp, hyp2, case_hyp2, hyp3, sufficient3;
        qed by CLAIM (parse_term "(\\n. c / &n pow k) --> &0"), hyp, hyp2, case_hyp2, first, second;
      end;
    qed by REWRITE_TAC [real_pow; REAL_DIV_DISTRIB_R], sufficient;
  end;
qed by INDUCT_TAC, base, step;
|miz}))]);;
(* }}} *)

let LIM_INV_CON = prove_by_refinement(
  `!c d k. 0 < k ==> (\n. c / (d * &n pow k)) --> &0`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:82:4:LIM_INV_CON:0", {miz|!(c:real) (d:real) (k:num).
    0 < (k:num)
    ==> (\(n:num).
             (real_div:real->real->real) (c:real)
             ((real_mul:real->real->real) (d:real)
             ((real_pow:real->num->real)
              ((real_of_num:num->real)(n:num))
             (k:num)))) tends_num_real
        (real_of_num:num->real)0 [1]
proof
  !(d:real) (c:real) (k:num).
      0 < (k:num)
      ==> (\(n:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               (d:real))
               ((real_div:real->real->real) (c:real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               (k:num)))) tends_num_real
          (real_of_num:num->real)0 [2]
  proof
    let d c be real;
    let k be num;
    assume 0 < (k:num) [3];
    (\(n:num).
         (real_div:real->real->real) ((real_of_num:num->real)1)
         (d:real)) tends_num_real
    (real_div:real->real->real) ((real_of_num:num->real)1) (d:real) [4]
      by MIZ3_HOL_CONTEXT [""] (MATCH_ACCEPT_TAC SEQ_CONST),3;
    0 < (k:num)
    ==> (\(n:num).
             (real_div:real->real->real) (c:real)
             ((real_pow:real->num->real)
              ((real_of_num:num->real)(n:num))
             (k:num))) tends_num_real
        (real_of_num:num->real)0 [5] from MATCH_ACCEPT_TAC LIM_INV_1NP;
    (\(n:num).
         (real_div:real->real->real) (c:real)
         ((real_pow:real->num->real) ((real_of_num:num->real)(n:num))
         (k:num))) tends_num_real
    (real_of_num:num->real)0 [6]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,5;
    (\(n:num).
         (real_div:real->real->real) ((real_of_num:num->real)1)
         (d:real)) tends_num_real
    (real_div:real->real->real) ((real_of_num:num->real)1) (d:real) /\
    (\(n:num).
         (real_div:real->real->real) (c:real)
         ((real_pow:real->num->real) ((real_of_num:num->real)(n:num))
         (k:num))) tends_num_real
    (real_of_num:num->real)0 [7]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,4,6;
    (\(n:num).
         (real_mul:real->real->real)
         ((real_div:real->real->real) ((real_of_num:num->real)1)
         (d:real))
         ((real_div:real->real->real) (c:real)
         ((real_pow:real->num->real) ((real_of_num:num->real)(n:num))
         (k:num)))) tends_num_real
    (real_mul:real->real->real)
    ((real_div:real->real->real) ((real_of_num:num->real)1) (d:real))
    ((real_of_num:num->real)0) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC SEQ_MUL),3,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "&0 = (&1 / d) * &0")]),3,8;
  !(c:real) (d:real) (k:num).
      0 < (k:num)
      ==> (\(n:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               (d:real))
               ((real_div:real->real->real) (c:real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               (k:num)))) tends_num_real
          (real_of_num:num->real)0 [9]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_DIV_DISTRIB_R]),9;
|miz}))]);;
(* }}} *)

let LIM_NN = prove_by_refinement(
  `(\n. &n / &n) --> &1`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:96:4:LIM_NN:0", {miz|(\n. &n / &n) --> &1
proof
  forall e.
      &0 < e ==> (exists N. forall n. n >= N ==> abs (&n / &n - &1) < e) [sufficient]
  proof
    let e be real;
    assume &0 < e [hyp];
    take 1;
    forall n. 1 <= n ==> abs (&n / &n - &1) < e [sufficient2]
    proof
      let n be num;
      assume 1 <= n [hyp2];
      ~(&n = &0) [first]
      proof
        &0 < &n [sufficient3] by ASM_MESON_TAC [REAL_LE; REAL_ARITH (parse_term "&0 < &1"); REAL_LTE_TRANS], hyp, hyp2;
      qed by MATCH_MP_TAC REAL_LT_IMP_NZ, sufficient3;
      ~(&n = &0) ==> abs (&n / &n - &1) < e [second]
      proof
        assume ~(&n = &0) [hyp3];
      qed by ASM_SIMP_TAC [REAL_DIV_REFL; real_sub; REAL_ADD_RINV; ABS_0], hyp, hyp3;
    qed by CLAIM (parse_term "~(&n = &0)"), hyp, hyp2, first, second;
  qed by REWRITE_TAC [GT; GE], sufficient2;
qed by REWRITE_TAC [SEQ], sufficient;
|miz}))]);;
(* }}} *)

let LIM_NNC = prove_by_refinement(
  `~(k = &0) ==> (\n. (k * &n) / (k * &n)) --> &1`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:113:4:LIM_NNC:0", {miz|parameter k be real;
~(k = &0) ==> (\n. (k * &n) / (k * &n)) --> &1
proof
  ~(k = &0) ==> (\n. k / k * &n / &n) --> &1 [sufficient]
  proof
    ~(k = &0) ==> (\n. k / k * &n / &n) --> &1 * &1 [sufficient2]
    proof
      assume ~(k = &0) [hyp];
      (\n. k / k) --> &1 /\ (\n. &n / &n) --> &1 [sufficient3]
      proof
        thus (\n. k / k) --> &1 by (ASM_SIMP_TAC [real_div; REAL_MUL_RINV] THEN MATCH_ACCEPT_TAC SEQ_CONST), hyp;
        thus (\n. &n / &n) --> &1 by MATCH_ACCEPT_TAC LIM_NN, hyp;
      end;
    qed by MATCH_MP_TAC SEQ_MUL, sufficient3;
  qed by ONCE_REWRITE_TAC [REAL_ARITH (parse_term "&1 = &1 * &1")], sufficient2;
qed by REWRITE_TAC [REAL_DIV_DISTRIB_2], sufficient;
|miz}))]);;
(* }}} *)

let LIM_MONO = prove_by_refinement(
  `!c d a b. ~(d = &0) /\ a < b ==> (\n. (c * &n pow a) / (d * &n pow b)) --> &0`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:128:4:LIM_MONO:0", {miz|!(c:real) (d:real) (a:num) (b:num).
    ~((d:real) = (real_of_num:num->real)0) /\ (a:num) < (b:num)
    ==> (\(n:num).
             (real_div:real->real->real)
             ((real_mul:real->real->real) (c:real)
             ((real_pow:real->num->real)
              ((real_of_num:num->real)(n:num))
             (a:num)))
             ((real_mul:real->real->real) (d:real)
             ((real_pow:real->num->real)
              ((real_of_num:num->real)(n:num))
             (b:num)))) tends_num_real
        (real_of_num:num->real)0 [1]
proof
  let c be real;
  !(d:real) (a:num) (b:num).
      ~((d:real) = (real_of_num:num->real)0) /\ (a:num) < (b:num)
      ==> (\(n:num).
               (real_div:real->real->real)
               ((real_mul:real->real->real) (c:real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               (a:num)))
               ((real_mul:real->real->real) (d:real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               (b:num)))) tends_num_real
          (real_of_num:num->real)0 [2]
  proof
    let d be real;
    !(b:num).
        0 < (b:num)
        ==> ~((d:real) = (real_of_num:num->real)0)
        ==> (\(n:num).
                 (real_div:real->real->real)
                 ((real_mul:real->real->real) (c:real)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(n:num))
                 0))
                 ((real_mul:real->real->real) (d:real)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(n:num))
                 (b:num)))) tends_num_real
            (real_of_num:num->real)0 [3]
    proof
      let b be num;
      assume 0 < (b:num) [4];
      assume ~((d:real) = (real_of_num:num->real)0) [5];
      0 < (b:num)
      ==> (\(n:num).
               (real_div:real->real->real) (c:real)
               ((real_mul:real->real->real) (d:real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               (b:num)))) tends_num_real
          (real_of_num:num->real)0 [6]
        by MIZ3_HOL_CONTEXT [""] (MATCH_ACCEPT_TAC LIM_INV_CON),5;
      (\(n:num).
           (real_div:real->real->real) (c:real)
           ((real_mul:real->real->real) (d:real)
           ((real_pow:real->num->real) ((real_of_num:num->real)(n:num))
           (b:num)))) tends_num_real
      (real_of_num:num->real)0 [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),5,4,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [real_pow; REAL_MUL_RID]),5,4,7;
    !(b:num).
        ~((d:real) = (real_of_num:num->real)0) /\ 0 < (b:num)
        ==> (\(n:num).
                 (real_div:real->real->real)
                 ((real_mul:real->real->real) (c:real)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(n:num))
                 0))
                 ((real_mul:real->real->real) (d:real)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(n:num))
                 (b:num)))) tends_num_real
            (real_of_num:num->real)0 [8]
      by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),3;
    !(a:num).
        (!(b:num).
             ~((d:real) = (real_of_num:num->real)0) /\
             (a:num) < (b:num)
             ==> (\(n:num).
                      (real_div:real->real->real)
                      ((real_mul:real->real->real) (c:real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)(n:num))
                      (a:num)))
                      ((real_mul:real->real->real) (d:real)
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)(n:num))
                      (b:num)))) tends_num_real
                 (real_of_num:num->real)0)
        ==> (!(b:num).
                 ~((d:real) = (real_of_num:num->real)0) /\
                 (SUC:num->num) (a:num) < (b:num)
                 ==> (\(n:num).
                          (real_div:real->real->real)
                          ((real_mul:real->real->real) (c:real)
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)(n:num))
                          ((SUC:num->num) (a:num))))
                          ((real_mul:real->real->real) (d:real)
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)(n:num))
                          (b:num)))) tends_num_real
                     (real_of_num:num->real)0) [9]
    proof
      let a be num;
      assume !(b:num).
                 ~((d:real) = (real_of_num:num->real)0) /\
                 (a:num) < (b:num)
                 ==> (\(n:num).
                          (real_div:real->real->real)
                          ((real_mul:real->real->real) (c:real)
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)(n:num))
                          (a:num)))
                          ((real_mul:real->real->real) (d:real)
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)(n:num))
                          (b:num)))) tends_num_real
                     (real_of_num:num->real)0 [10];
      !(b:num).
          (SUC:num->num) (a:num) < (b:num)
          ==> ~((d:real) = (real_of_num:num->real)0)
          ==> (\(n:num).
                   (real_div:real->real->real)
                   ((real_mul:real->real->real) (c:real)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(n:num))
                   ((SUC:num->num) (a:num))))
                   ((real_mul:real->real->real) (d:real)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(n:num))
                   (b:num)))) tends_num_real
              (real_of_num:num->real)0 [11]
      proof
        let b be num;
        assume (SUC:num->num) (a:num) < (b:num) [12];
        assume ~((d:real) = (real_of_num:num->real)0) [13];
        (SUC:num->num) (a:num) < (b:num)
        ==> (b:num) = (SUC:num->num) ((PRE:num->num) (b:num)) [14]
          by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),10,13;
        (b:num) = (SUC:num->num) ((PRE:num->num) (b:num)) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM MP_TAC),10,13,12,14;
        (b:num) = (SUC:num->num) ((PRE:num->num) (b:num))
        ==> (\(n:num).
                 (real_div:real->real->real)
                 ((real_mul:real->real->real) (c:real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(n:num))
                 (a:num))))
                 ((real_mul:real->real->real) (d:real)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(n:num))
                 (b:num)))) tends_num_real
            (real_of_num:num->real)0 [16]
        proof
          assume (b:num) = (SUC:num->num) ((PRE:num->num) (b:num)) [17];
          (\(n:num).
               (real_div:real->real->real)
               ((real_of_num:num->real)(n:num))
               ((real_of_num:num->real)(n:num))) tends_num_real
          (real_of_num:num->real)1 [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MATCH_ACCEPT_TAC LIM_NN),10,13,12,17;
          (SUC:num->num) (a:num) < (b:num)
          ==> (a:num) < (PRE:num->num) (b:num) [19]
            by MIZ3_HOL_CONTEXT ["Z-3"; "Z-2"; "Z-1"; "Z-0"] (ARITH_TAC),10,13,12,17;
          (a:num) < (PRE:num->num) (b:num) [20]
            by MIZ3_HOL_BRANCHES ["Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-1" MP_TAC),10,13,12,17,19;
          ~((d:real) = (real_of_num:num->real)0) /\
          (a:num) < (PRE:num->num) (b:num) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),10,13,12,17,20;
          (\(n:num).
               (real_div:real->real->real)
               ((real_mul:real->real->real) (c:real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               (a:num)))
               ((real_mul:real->real->real) (d:real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               ((PRE:num->num) (b:num))))) tends_num_real
          (real_of_num:num->real)0 [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),10,13,12,17,21;
          (\(n:num).
               (real_div:real->real->real)
               ((real_of_num:num->real)(n:num))
               ((real_of_num:num->real)(n:num))) tends_num_real
          (real_of_num:num->real)1 /\
          (\(n:num).
               (real_div:real->real->real)
               ((real_mul:real->real->real) (c:real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               (a:num)))
               ((real_mul:real->real->real) (d:real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               ((PRE:num->num) (b:num))))) tends_num_real
          (real_of_num:num->real)0 [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),10,13,12,17,18,22;
          (\(n:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((real_of_num:num->real)(n:num)))
               ((real_div:real->real->real)
                ((real_mul:real->real->real) (c:real)
                ((real_pow:real->num->real)
                 ((real_of_num:num->real)(n:num))
                (a:num)))
               ((real_mul:real->real->real) (d:real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               ((PRE:num->num) (b:num)))))) tends_num_real
          (real_mul:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)0) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC SEQ_MUL),10,13,12,17,23;
          (\(n:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((real_of_num:num->real)(n:num)))
               ((real_div:real->real->real)
                ((real_mul:real->real->real) (c:real)
                ((real_pow:real->num->real)
                 ((real_of_num:num->real)(n:num))
                (a:num)))
               ((real_mul:real->real->real) (d:real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               ((PRE:num->num) (b:num)))))) tends_num_real
          (real_of_num:num->real)0 [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "&0 = &1 * &0")]),10,13,12,17,24;
          (\(n:num).
               (real_div:real->real->real)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((real_mul:real->real->real) (c:real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               (a:num))))
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((real_mul:real->real->real) (d:real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               ((PRE:num->num) (b:num)))))) tends_num_real
          (real_of_num:num->real)0 [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_DIV_DISTRIB_2]),10,13,12,17,25;
          (\(n:num).
               (real_div:real->real->real)
               ((real_mul:real->real->real) (c:real)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               (a:num))))
               ((real_mul:real->real->real) (d:real)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               ((PRE:num->num) (b:num)))))) tends_num_real
          (real_of_num:num->real)0 [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "a * b * c = b * a * c")]),10,13,12,17,26;
          (\(n:num).
               (real_div:real->real->real)
               ((real_mul:real->real->real) (c:real)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               (a:num))))
               ((real_mul:real->real->real) (d:real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               ((SUC:num->num) ((PRE:num->num) (b:num)))))) tends_num_real
          (real_of_num:num->real)0 [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [real_pow]),10,13,12,17,27;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_ASM_REWRITE_TAC []),10,13,12,17,28;
        (\(n:num).
             (real_div:real->real->real)
             ((real_mul:real->real->real) (c:real)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(n:num))
             ((real_pow:real->num->real)
              ((real_of_num:num->real)(n:num))
             (a:num))))
             ((real_mul:real->real->real) (d:real)
             ((real_pow:real->num->real)
              ((real_of_num:num->real)(n:num))
             (b:num)))) tends_num_real
        (real_of_num:num->real)0 [29]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CLAIM (parse_term "(b = SUC(PRE b))")),10,13,12,15,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [real_pow]),10,13,12,29;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),10,11;
  qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),8,9;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}))]);;
(* }}} *)

let LIM_POLY_LT = prove_by_refinement(
  `!p k. LENGTH p <= k ==> (\n. poly p (&n) / &n pow k) --> &0`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:158:4:LIM_POLY_LT:0", {miz|!(p:(real)list) (k:num).
    (LENGTH:(real)list->num) (p:(real)list) <= (k:num)
    ==> (\(n:num).
             (real_div:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list)
             ((real_of_num:num->real)(n:num)))
             ((real_pow:real->num->real)
              ((real_of_num:num->real)(n:num))
             (k:num))) tends_num_real
        (real_of_num:num->real)0 [1]
proof
  !(k:num).
      0 <= (k:num)
      ==> (\(n:num).
               (real_div:real->real->real) ((real_of_num:num->real)0)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               (k:num))) tends_num_real
          (real_of_num:num->real)0 [2]
  proof
    let k be num;
    assume 0 <= (k:num) [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [REAL_DIV_LZERO; SEQ_CONST]),3;
  !(k:num).
      (LENGTH:(real)list->num) [] <= (k:num)
      ==> (\(n:num).
               (real_div:real->real->real)
               ((poly:(real)list->real->real) []
               ((real_of_num:num->real)(n:num)))
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               (k:num))) tends_num_real
          (real_of_num:num->real)0 [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [poly; LENGTH]),2;
  !(h:real) (t:(real)list).
      (!(k:num).
           (LENGTH:(real)list->num) (t:(real)list) <= (k:num)
           ==> (\(n:num).
                    (real_div:real->real->real)
                    ((poly:(real)list->real->real) (t:(real)list)
                    ((real_of_num:num->real)(n:num)))
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)(n:num))
                    (k:num))) tends_num_real
               (real_of_num:num->real)0)
      ==> (!(k:num).
               (LENGTH:(real)list->num)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)) <=
               (k:num)
               ==> (\(n:num).
                        (real_div:real->real->real)
                        ((poly:(real)list->real->real)
                         ((CONS:real->(real)list->(real)list) (h:real)
                         (t:(real)list))
                        ((real_of_num:num->real)(n:num)))
                        ((real_pow:real->num->real)
                         ((real_of_num:num->real)(n:num))
                        (k:num))) tends_num_real
                   (real_of_num:num->real)0) [5]
  proof
    let h be real;
    let t be (real)list;
    assume !(k:num).
               (LENGTH:(real)list->num) (t:(real)list) <= (k:num)
               ==> (\(n:num).
                        (real_div:real->real->real)
                        ((poly:(real)list->real->real) (t:(real)list)
                        ((real_of_num:num->real)(n:num)))
                        ((real_pow:real->num->real)
                         ((real_of_num:num->real)(n:num))
                        (k:num))) tends_num_real
                   (real_of_num:num->real)0 [6];
    !(k:num).
        (SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)) <=
        (k:num)
        ==> (\(n:num).
                 (real_div:real->real->real)
                 ((real_add:real->real->real) (h:real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((poly:(real)list->real->real) (t:(real)list)
                 ((real_of_num:num->real)(n:num)))))
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(n:num))
                 (k:num))) tends_num_real
            (real_of_num:num->real)0 [7]
    proof
      let k be num;
      assume (SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)) <=
             (k:num) [8];
      (SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)) <=
      (k:num)
      ==> ~((k:num) = 0) [9] by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),6;
      ~((k:num) = 0) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),6,8,9;
      ~((k:num) = 0)
      ==> (\(n:num).
               (real_div:real->real->real)
               ((real_add:real->real->real) (h:real)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((poly:(real)list->real->real) (t:(real)list)
               ((real_of_num:num->real)(n:num)))))
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               (k:num))) tends_num_real
          (real_of_num:num->real)0 [11]
      proof
        assume ~((k:num) = 0) [12];
        (SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)) <=
        (k:num)
        ==> (LENGTH:(real)list->num) (t:(real)list) <=
            (PRE:num->num) (k:num) [13]
          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"] (ARITH_TAC),6,8,12;
        (LENGTH:(real)list->num) (t:(real)list) <=
        (PRE:num->num) (k:num) [14]
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-1" MP_TAC),6,8,12,13;
        (\(n:num).
             (real_div:real->real->real)
             ((poly:(real)list->real->real) (t:(real)list)
             ((real_of_num:num->real)(n:num)))
             ((real_pow:real->num->real)
              ((real_of_num:num->real)(n:num))
             ((PRE:num->num) (k:num)))) tends_num_real
        (real_of_num:num->real)0
        ==> (\(n:num).
                 (real_div:real->real->real)
                 ((real_add:real->real->real) (h:real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((poly:(real)list->real->real) (t:(real)list)
                 ((real_of_num:num->real)(n:num)))))
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(n:num))
                 (k:num))) tends_num_real
            (real_of_num:num->real)0 [15]
        proof
          assume (\(n:num).
                      (real_div:real->real->real)
                      ((poly:(real)list->real->real) (t:(real)list)
                      ((real_of_num:num->real)(n:num)))
                      ((real_pow:real->num->real)
                       ((real_of_num:num->real)(n:num))
                      ((PRE:num->num) (k:num)))) tends_num_real
                 (real_of_num:num->real)0 [16];
          ~((k:num) = 0) ==> 0 < (k:num) [17]
            by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""] (ARITH_TAC),6,8,12,16;
          0 < (k:num) [18]
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""] 1 (USE_THEN "Z-0" MP_TAC),6,8,12,16,17;
          (\(n:num).
               (real_div:real->real->real) (h:real)
               ((real_mul:real->real->real) ((real_of_num:num->real)1)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               (k:num)))) tends_num_real
          (real_of_num:num->real)0 [19]
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""] 1 (MATCH_MP_TAC LIM_INV_CON),6,8,12,16,18;
          (\(n:num).
               (real_div:real->real->real) (h:real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               (k:num))) tends_num_real
          (real_of_num:num->real)0 [20]
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "n pow k = &1 * n pow k")]),6,8,12,16,19;
          ~((k:num) = 0)
          ==> (k:num) = (SUC:num->num) ((PRE:num->num) (k:num)) [21]
            by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""] (ARITH_TAC),6,8,12,16;
          (k:num) = (SUC:num->num) ((PRE:num->num) (k:num)) [22]
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""] 1 (USE_THEN "Z-0" MP_TAC),6,8,12,16,21;
          (k:num) = (SUC:num->num) ((PRE:num->num) (k:num))
          ==> (\(n:num).
                   (real_div:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)(n:num))
                   ((poly:(real)list->real->real) (t:(real)list)
                   ((real_of_num:num->real)(n:num))))
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(n:num))
                   (k:num))) tends_num_real
              (real_of_num:num->real)0 [23]
          proof
            assume (k:num) = (SUC:num->num) ((PRE:num->num) (k:num)) [24];
            (\(n:num).
                 (real_div:real->real->real)
                 ((real_of_num:num->real)(n:num))
                 ((real_of_num:num->real)(n:num))) tends_num_real
            (real_of_num:num->real)1 [25]
              by MIZ3_HOL_CONTEXT ["Z-2"; "Z-1"; "Z-0"; ""; ""] (MATCH_ACCEPT_TAC LIM_NN),6,8,12,16,24;
            (\(n:num).
                 (real_div:real->real->real)
                 ((real_of_num:num->real)(n:num))
                 ((real_of_num:num->real)(n:num))) tends_num_real
            (real_of_num:num->real)1 /\
            (\(n:num).
                 (real_div:real->real->real)
                 ((poly:(real)list->real->real) (t:(real)list)
                 ((real_of_num:num->real)(n:num)))
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(n:num))
                 ((PRE:num->num) (k:num)))) tends_num_real
            (real_of_num:num->real)0 [26]
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 2 (CONJ_TAC),6,8,12,16,24,25,16;
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_of_num:num->real)(n:num)))
                 ((real_div:real->real->real)
                  ((poly:(real)list->real->real) (t:(real)list)
                  ((real_of_num:num->real)(n:num)))
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(n:num))
                 ((PRE:num->num) (k:num))))) tends_num_real
            (real_mul:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)0) [27]
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (MATCH_MP_TAC SEQ_MUL),6,8,12,16,24,26;
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_of_num:num->real)(n:num)))
                 ((real_div:real->real->real)
                  ((poly:(real)list->real->real) (t:(real)list)
                  ((real_of_num:num->real)(n:num)))
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(n:num))
                 ((PRE:num->num) (k:num))))) tends_num_real
            (real_of_num:num->real)0 [28]
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "&0 = &1 * &0")]),6,8,12,16,24,27;
            (\(n:num).
                 (real_div:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((poly:(real)list->real->real) (t:(real)list)
                 ((real_of_num:num->real)(n:num))))
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(n:num))
                 ((PRE:num->num) (k:num))))) tends_num_real
            (real_of_num:num->real)0 [29]
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (REWRITE_TAC [REAL_DIV_DISTRIB_2]),6,8,12,16,24,28;
            (\(n:num).
                 (real_div:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((poly:(real)list->real->real) (t:(real)list)
                 ((real_of_num:num->real)(n:num))))
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(n:num))
                 ((SUC:num->num) ((PRE:num->num) (k:num))))) tends_num_real
            (real_of_num:num->real)0 [30]
              by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (REWRITE_TAC [real_pow]),6,8,12,16,24,29;
          qed
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (ONCE_ASM_REWRITE_TAC []),6,8,12,16,24,30;
          (\(n:num).
               (real_div:real->real->real)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((poly:(real)list->real->real) (t:(real)list)
               ((real_of_num:num->real)(n:num))))
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               (k:num))) tends_num_real
          (real_of_num:num->real)0 [31]
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""] 2 (CLAIM (parse_term "k = SUC (PRE k)")),6,8,12,16,22,23;
          (\(n:num).
               (real_div:real->real->real) (h:real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               (k:num))) tends_num_real
          (real_of_num:num->real)0 /\
          (\(n:num).
               (real_div:real->real->real)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((poly:(real)list->real->real) (t:(real)list)
               ((real_of_num:num->real)(n:num))))
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               (k:num))) tends_num_real
          (real_of_num:num->real)0 [32]
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""] 2 (CONJ_TAC),6,8,12,16,20,31;
          (\(n:num).
               (real_add:real->real->real)
               ((real_div:real->real->real) (h:real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               (k:num)))
               ((real_div:real->real->real)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(n:num))
                ((poly:(real)list->real->real) (t:(real)list)
                ((real_of_num:num->real)(n:num))))
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               (k:num)))) tends_num_real
          (real_add:real->real->real) ((real_of_num:num->real)0)
          ((real_of_num:num->real)0) [33]
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""] 1 (MATCH_MP_TAC SEQ_ADD),6,8,12,16,32;
          (\(n:num).
               (real_add:real->real->real)
               ((real_div:real->real->real) (h:real)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               (k:num)))
               ((real_div:real->real->real)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(n:num))
                ((poly:(real)list->real->real) (t:(real)list)
                ((real_of_num:num->real)(n:num))))
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               (k:num)))) tends_num_real
          (real_of_num:num->real)0 [34]
            by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "&0 = &0 + &0")]),6,8,12,16,33;
        qed
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"; ""] 1 (REWRITE_TAC [REAL_DIV_ADD_DISTRIB]),6,8,12,16,34;
        (LENGTH:(real)list->num) (t:(real)list) <=
        (PRE:num->num) (k:num)
        ==> (\(n:num).
                 (real_div:real->real->real)
                 ((real_add:real->real->real) (h:real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((poly:(real)list->real->real) (t:(real)list)
                 ((real_of_num:num->real)(n:num)))))
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(n:num))
                 (k:num))) tends_num_real
            (real_of_num:num->real)0 [35]
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 1 (DISCH_THEN (fun x -> FIRST_ASSUM (fun y -> MP_TAC (MATCH_MP y x)))),6,8,12,15;
        (\(n:num).
             (real_div:real->real->real)
             ((real_add:real->real->real) (h:real)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(n:num))
             ((poly:(real)list->real->real) (t:(real)list)
             ((real_of_num:num->real)(n:num)))))
             ((real_pow:real->num->real)
              ((real_of_num:num->real)(n:num))
             (k:num))) tends_num_real
        (real_of_num:num->real)0 [36]
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-1"; "Z-0"] 2 (CLAIM (parse_term "LENGTH t <= PRE k")),6,8,12,14,35;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (LABEL_ALL_TAC),6,8,12,36;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CLAIM (parse_term "~(k = 0)")),6,8,10,11;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [poly; LENGTH]),6,7;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),4,5;
|miz}))]);;

(* }}} *)

let LIM_POLY = prove_by_refinement(
  `!p. (0 < LENGTH p /\ ~(LAST p = &0)) ==>
     (\n. poly p (&n) / (LAST p * &n pow PRE (LENGTH p))) --> &1`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:200:4:LIM_POLY:0", {miz|!(p:(real)list).
    0 < (LENGTH:(real)list->num) (p:(real)list) /\
    ~((LAST:(real)list->real) (p:(real)list) =
      (real_of_num:num->real)0)
    ==> (\(n:num).
             (real_div:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list)
             ((real_of_num:num->real)(n:num)))
             ((real_mul:real->real->real)
              ((LAST:(real)list->real) (p:(real)list))
             ((real_pow:real->num->real)
              ((real_of_num:num->real)(n:num))
             ((PRE:num->num) ((LENGTH:(real)list->num) (p:(real)list)))))) tends_num_real
        (real_of_num:num->real)1 [1]
proof
  0 < (LENGTH:(real)list->num) [] /\
  ~((LAST:(real)list->real) [] = (real_of_num:num->real)0)
  ==> (\(n:num).
           (real_div:real->real->real)
           ((poly:(real)list->real->real) []
           ((real_of_num:num->real)(n:num)))
           ((real_mul:real->real->real) ((LAST:(real)list->real) [])
           ((real_pow:real->num->real) ((real_of_num:num->real)(n:num))
           ((PRE:num->num) ((LENGTH:(real)list->num) []))))) tends_num_real
      (real_of_num:num->real)1 [2] by REWRITE_TAC [LENGTH; LT];
  !(h:real) (t:(real)list).
      (0 < (LENGTH:(real)list->num) (t:(real)list) /\
       ~((LAST:(real)list->real) (t:(real)list) =
         (real_of_num:num->real)0)
       ==> (\(n:num).
                (real_div:real->real->real)
                ((poly:(real)list->real->real) (t:(real)list)
                ((real_of_num:num->real)(n:num)))
                ((real_mul:real->real->real)
                 ((LAST:(real)list->real) (t:(real)list))
                ((real_pow:real->num->real)
                 ((real_of_num:num->real)(n:num))
                ((PRE:num->num)
                ((LENGTH:(real)list->num) (t:(real)list)))))) tends_num_real
           (real_of_num:num->real)1)
      ==> 0 <
          (LENGTH:(real)list->num)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) /\
          ~((LAST:(real)list->real)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list)) =
            (real_of_num:num->real)0)
      ==> (\(n:num).
               (real_div:real->real->real)
               ((poly:(real)list->real->real)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list))
               ((real_of_num:num->real)(n:num)))
               ((real_mul:real->real->real)
                ((LAST:(real)list->real)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list)))
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               ((PRE:num->num)
               ((LENGTH:(real)list->num)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))))))) tends_num_real
          (real_of_num:num->real)1 [3]
  proof
    let h be real;
    let t be (real)list;
    assume 0 < (LENGTH:(real)list->num) (t:(real)list) /\
           ~((LAST:(real)list->real) (t:(real)list) =
             (real_of_num:num->real)0)
           ==> (\(n:num).
                    (real_div:real->real->real)
                    ((poly:(real)list->real->real) (t:(real)list)
                    ((real_of_num:num->real)(n:num)))
                    ((real_mul:real->real->real)
                     ((LAST:(real)list->real) (t:(real)list))
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)(n:num))
                    ((PRE:num->num)
                    ((LENGTH:(real)list->num) (t:(real)list)))))) tends_num_real
               (real_of_num:num->real)1 [4];
    ~((LAST:(real)list->real)
      ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
      (real_of_num:num->real)0)
    ==> 0 < (SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list))
    ==> (\(n:num).
             (real_div:real->real->real)
             ((real_add:real->real->real) (h:real)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(n:num))
             ((poly:(real)list->real->real) (t:(real)list)
             ((real_of_num:num->real)(n:num)))))
             ((real_mul:real->real->real)
              ((LAST:(real)list->real)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list)))
             ((real_pow:real->num->real)
              ((real_of_num:num->real)(n:num))
             ((PRE:num->num)
             ((SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list))))))) tends_num_real
        (real_of_num:num->real)1 [5]
    proof
      assume ~((LAST:(real)list->real)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)) =
               (real_of_num:num->real)0) [6];
      assume 0 <
             (SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)) [7];
      (t:(real)list) = []
      ==> (\(n:num).
               (real_div:real->real->real)
               ((real_add:real->real->real) (h:real)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((poly:(real)list->real->real) (t:(real)list)
               ((real_of_num:num->real)(n:num)))))
               ((real_mul:real->real->real)
                ((LAST:(real)list->real)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list)))
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               ((PRE:num->num)
               ((SUC:num->num)
               ((LENGTH:(real)list->num) (t:(real)list))))))) tends_num_real
          (real_of_num:num->real)1 [8]
      proof
        assume (t:(real)list) = [] [9];
        ~((h:real) = (real_of_num:num->real)0) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LAST]),4,7,6,9;
        ~((h:real) = (real_of_num:num->real)0)
        ==> (\(n:num).
                 (real_mul:real->real->real)
                 ((real_div:real->real->real) (h:real) (h:real))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)1))) tends_num_real
            (real_of_num:num->real)1 [11]
        proof
          assume ~((h:real) = (real_of_num:num->real)0) [12];
          (\(n:num). (real_of_num:num->real)1) tends_num_real
          (real_of_num:num->real)1 [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MATCH_ACCEPT_TAC SEQ_CONST),4,7,6,9,12;
          (\(n:num). (real_div:real->real->real) (h:real) (h:real)) tends_num_real
          (real_of_num:num->real)1 [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIV_ID]),4,7,6,9,12,13;
          (\(n:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)1)) tends_num_real
          (real_of_num:num->real)1 [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [DIV_ID; REAL_10]),4,7,6,9,12,13;
          (\(n:num). (real_div:real->real->real) (h:real) (h:real)) tends_num_real
          (real_of_num:num->real)1 /\
          (\(n:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)1)) tends_num_real
          (real_of_num:num->real)1 [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),4,7,6,9,12,14,15;
          (\(n:num).
               (real_mul:real->real->real)
               ((real_div:real->real->real) (h:real) (h:real))
               ((real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)1))) tends_num_real
          (real_mul:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)1) [17]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SEQ_MUL),4,7,6,9,12,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CONV_TAC
  (RAND_CONV (ONCE_REWRITE_CONV [REAL_ARITH (parse_term "&1 = &1 * &1")]))),4,7,6,9,12,17;
        (\(n:num).
             (real_mul:real->real->real)
             ((real_div:real->real->real) (h:real) (h:real))
             ((real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)1))) tends_num_real
        (real_of_num:num->real)1 [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CLAIM (parse_term "~(h = &0)")),4,7,6,9,10,11;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [PRE;
  real_pow;
  REAL_POW_1;
  LAST;
  poly;
  REAL_MUL_RZERO;
  REAL_ADD_RID;
  LENGTH;
  REAL_DIV_DISTRIB_L]),4,7,6,9,18;
      ~((t:(real)list) = [])
      ==> (\(n:num).
               (real_div:real->real->real)
               ((real_add:real->real->real) (h:real)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((poly:(real)list->real->real) (t:(real)list)
               ((real_of_num:num->real)(n:num)))))
               ((real_mul:real->real->real)
                ((LAST:(real)list->real)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list)))
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               ((PRE:num->num)
               ((SUC:num->num)
               ((LENGTH:(real)list->num) (t:(real)list))))))) tends_num_real
          (real_of_num:num->real)1 [19]
      proof
        assume ~((t:(real)list) = []) [20];
        (LAST:(real)list->real)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
        (LAST:(real)list->real) (t:(real)list) [21]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [LAST]),4,7,6,20;
        (LAST:(real)list->real)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
        (LAST:(real)list->real) (t:(real)list)
        ==> (\(n:num).
                 (real_div:real->real->real)
                 ((real_add:real->real->real) (h:real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((poly:(real)list->real->real) (t:(real)list)
                 ((real_of_num:num->real)(n:num)))))
                 ((real_mul:real->real->real)
                  ((LAST:(real)list->real)
                  ((CONS:real->(real)list->(real)list) (h:real)
                  (t:(real)list)))
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(n:num))
                 ((PRE:num->num)
                 ((SUC:num->num)
                 ((LENGTH:(real)list->num) (t:(real)list))))))) tends_num_real
            (real_of_num:num->real)1 [22]
        proof
          assume (LAST:(real)list->real)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list)) =
                 (LAST:(real)list->real) (t:(real)list) [23];
          ~((LENGTH:(real)list->num) (t:(real)list) = 0) [24]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LENGTH_0]),4,7,6,20,23;
          ~((LENGTH:(real)list->num) (t:(real)list) = 0)
          ==> (\(n:num).
                   (real_div:real->real->real) (h:real)
                   ((real_mul:real->real->real)
                    ((LAST:(real)list->real) (t:(real)list))
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(n:num))
                   ((LENGTH:(real)list->num) (t:(real)list))))) tends_num_real
              (real_of_num:num->real)0 /\
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)(n:num))
                   ((poly:(real)list->real->real) (t:(real)list)
                   ((real_of_num:num->real)(n:num))))
                   ((real_mul:real->real->real)
                    ((LAST:(real)list->real) (t:(real)list))
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(n:num))
                   ((LENGTH:(real)list->num) (t:(real)list))))) tends_num_real
              (real_of_num:num->real)1 [25]
          proof
            assume ~((LENGTH:(real)list->num) (t:(real)list) = 0) [26];
            ~((LENGTH:(real)list->num) (t:(real)list) = 0)
            ==> 0 < (LENGTH:(real)list->num) (t:(real)list) [27]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),4,7,6,20,23;
            0 < (LENGTH:(real)list->num) (t:(real)list) [28]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),4,7,6,20,23,26,27;
            (\(n:num).
                 (real_div:real->real->real) (h:real)
                 ((real_mul:real->real->real)
                  ((LAST:(real)list->real) (t:(real)list))
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(n:num))
                 ((LENGTH:(real)list->num) (t:(real)list))))) tends_num_real
            (real_of_num:num->real)0 [29]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LIM_INV_CON),4,7,6,20,23,26,28;
            ~((LENGTH:(real)list->num) (t:(real)list) = 0)
            ==> (LENGTH:(real)list->num) (t:(real)list) =
                (SUC:num->num)
                ((PRE:num->num)
                ((LENGTH:(real)list->num) (t:(real)list))) [30]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),4,7,6,20,23;
            (LENGTH:(real)list->num) (t:(real)list) =
            (SUC:num->num)
            ((PRE:num->num) ((LENGTH:(real)list->num) (t:(real)list))) [31]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),4,7,6,20,23,26,30;
            (LENGTH:(real)list->num) (t:(real)list) =
            (SUC:num->num)
            ((PRE:num->num) ((LENGTH:(real)list->num) (t:(real)list)))
            ==> (\(n:num).
                     (real_div:real->real->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)(n:num))
                     ((poly:(real)list->real->real) (t:(real)list)
                     ((real_of_num:num->real)(n:num))))
                     ((real_mul:real->real->real)
                      ((LAST:(real)list->real) (t:(real)list))
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(n:num))
                     ((LENGTH:(real)list->num) (t:(real)list))))) tends_num_real
                (real_of_num:num->real)1 [32]
            proof
              assume (LENGTH:(real)list->num) (t:(real)list) =
                     (SUC:num->num)
                     ((PRE:num->num)
                     ((LENGTH:(real)list->num) (t:(real)list))) [33];
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_of_num:num->real)(n:num))
                   ((real_of_num:num->real)(n:num))) tends_num_real
              (real_of_num:num->real)1 [34]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (MATCH_ACCEPT_TAC LIM_NN),4,7,6,20,23,26,33;
              ~((LAST:(real)list->real) (t:(real)list) =
                (real_of_num:num->real)0) [35]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,7,6,20,23,26,33;
              0 < (LENGTH:(real)list->num) (t:(real)list) /\
              ~((LAST:(real)list->real) (t:(real)list) =
                (real_of_num:num->real)0) [36]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,7,6,20,23,26,33,28,35;
              (\(n:num).
                   (real_div:real->real->real)
                   ((poly:(real)list->real->real) (t:(real)list)
                   ((real_of_num:num->real)(n:num)))
                   ((real_mul:real->real->real)
                    ((LAST:(real)list->real) (t:(real)list))
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(n:num))
                   ((PRE:num->num)
                   ((LENGTH:(real)list->num) (t:(real)list)))))) tends_num_real
              (real_of_num:num->real)1 [37]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,7,6,20,23,26,33,36;
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_of_num:num->real)(n:num))
                   ((real_of_num:num->real)(n:num))) tends_num_real
              (real_of_num:num->real)1 /\
              (\(n:num).
                   (real_div:real->real->real)
                   ((poly:(real)list->real->real) (t:(real)list)
                   ((real_of_num:num->real)(n:num)))
                   ((real_mul:real->real->real)
                    ((LAST:(real)list->real) (t:(real)list))
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(n:num))
                   ((PRE:num->num)
                   ((LENGTH:(real)list->num) (t:(real)list)))))) tends_num_real
              (real_of_num:num->real)1 [38]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,7,6,20,23,26,33,34,37;
              (\(n:num).
                   (real_mul:real->real->real)
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)(n:num))
                   ((real_of_num:num->real)(n:num)))
                   ((real_div:real->real->real)
                    ((poly:(real)list->real->real) (t:(real)list)
                    ((real_of_num:num->real)(n:num)))
                   ((real_mul:real->real->real)
                    ((LAST:(real)list->real) (t:(real)list))
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(n:num))
                   ((PRE:num->num)
                   ((LENGTH:(real)list->num) (t:(real)list))))))) tends_num_real
              (real_mul:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)1) [39]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SEQ_MUL),4,7,6,20,23,26,33,38;
              (\(n:num).
                   (real_mul:real->real->real)
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)(n:num))
                   ((real_of_num:num->real)(n:num)))
                   ((real_div:real->real->real)
                    ((poly:(real)list->real->real) (t:(real)list)
                    ((real_of_num:num->real)(n:num)))
                   ((real_mul:real->real->real)
                    ((LAST:(real)list->real) (t:(real)list))
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(n:num))
                   ((PRE:num->num)
                   ((LENGTH:(real)list->num) (t:(real)list))))))) tends_num_real
              (real_of_num:num->real)1 [40]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "&1 = &1 * &1")]),4,7,6,20,23,26,33,39;
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)(n:num))
                   ((poly:(real)list->real->real) (t:(real)list)
                   ((real_of_num:num->real)(n:num))))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)(n:num))
                   ((real_mul:real->real->real)
                    ((LAST:(real)list->real) (t:(real)list))
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(n:num))
                   ((PRE:num->num)
                   ((LENGTH:(real)list->num) (t:(real)list))))))) tends_num_real
              (real_of_num:num->real)1 [41]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_DIV_DISTRIB_2]),4,7,6,20,23,26,33,40;
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)(n:num))
                   ((poly:(real)list->real->real) (t:(real)list)
                   ((real_of_num:num->real)(n:num))))
                   ((real_mul:real->real->real)
                    ((LAST:(real)list->real) (t:(real)list))
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)(n:num))
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(n:num))
                   ((PRE:num->num)
                   ((LENGTH:(real)list->num) (t:(real)list))))))) tends_num_real
              (real_of_num:num->real)1 [42]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "a * b * c = b * a * c")]),4,7,6,20,23,26,33,41;
              (\(n:num).
                   (real_div:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)(n:num))
                   ((poly:(real)list->real->real) (t:(real)list)
                   ((real_of_num:num->real)(n:num))))
                   ((real_mul:real->real->real)
                    ((LAST:(real)list->real) (t:(real)list))
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(n:num))
                   ((SUC:num->num)
                   ((PRE:num->num)
                   ((LENGTH:(real)list->num) (t:(real)list))))))) tends_num_real
              (real_of_num:num->real)1 [43]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_pow]),4,7,6,20,23,26,33,42;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_ASM_REWRITE_TAC []),4,7,6,20,23,26,33,43;
            (\(n:num).
                 (real_div:real->real->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)(n:num))
                 ((poly:(real)list->real->real) (t:(real)list)
                 ((real_of_num:num->real)(n:num))))
                 ((real_mul:real->real->real)
                  ((LAST:(real)list->real) (t:(real)list))
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(n:num))
                 ((LENGTH:(real)list->num) (t:(real)list))))) tends_num_real
            (real_of_num:num->real)1 [44]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "(LENGTH t = SUC (PRE (LENGTH t)))")),4,7,6,20,23,26,31,32;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,7,6,20,23,26,29,44;
          (\(n:num).
               (real_div:real->real->real) (h:real)
               ((real_mul:real->real->real)
                ((LAST:(real)list->real) (t:(real)list))
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               ((LENGTH:(real)list->num) (t:(real)list))))) tends_num_real
          (real_of_num:num->real)0 /\
          (\(n:num).
               (real_div:real->real->real)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((poly:(real)list->real->real) (t:(real)list)
               ((real_of_num:num->real)(n:num))))
               ((real_mul:real->real->real)
                ((LAST:(real)list->real) (t:(real)list))
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               ((LENGTH:(real)list->num) (t:(real)list))))) tends_num_real
          (real_of_num:num->real)1 [45]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CLAIM (parse_term "~(LENGTH t = 0)")),4,7,6,20,23,24,25;
          (\(n:num).
               (real_add:real->real->real)
               ((real_div:real->real->real) (h:real)
               ((real_mul:real->real->real)
                ((LAST:(real)list->real) (t:(real)list))
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               ((LENGTH:(real)list->num) (t:(real)list)))))
               ((real_div:real->real->real)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(n:num))
                ((poly:(real)list->real->real) (t:(real)list)
                ((real_of_num:num->real)(n:num))))
               ((real_mul:real->real->real)
                ((LAST:(real)list->real) (t:(real)list))
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               ((LENGTH:(real)list->num) (t:(real)list)))))) tends_num_real
          (real_add:real->real->real) ((real_of_num:num->real)0)
          ((real_of_num:num->real)1) [46]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SEQ_ADD),4,7,6,20,23,45;
          (\(n:num).
               (real_add:real->real->real)
               ((real_div:real->real->real) (h:real)
               ((real_mul:real->real->real)
                ((LAST:(real)list->real) (t:(real)list))
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               ((LENGTH:(real)list->num) (t:(real)list)))))
               ((real_div:real->real->real)
                ((real_mul:real->real->real)
                 ((real_of_num:num->real)(n:num))
                ((poly:(real)list->real->real) (t:(real)list)
                ((real_of_num:num->real)(n:num))))
               ((real_mul:real->real->real)
                ((LAST:(real)list->real) (t:(real)list))
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               ((LENGTH:(real)list->num) (t:(real)list)))))) tends_num_real
          (real_of_num:num->real)1 [47]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_ARITH (parse_term "&1 = &0 + &1")]),4,7,6,20,23,46;
          (\(n:num).
               (real_div:real->real->real)
               ((real_add:real->real->real) (h:real)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
               ((poly:(real)list->real->real) (t:(real)list)
               ((real_of_num:num->real)(n:num)))))
               ((real_mul:real->real->real)
                ((LAST:(real)list->real) (t:(real)list))
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               ((LENGTH:(real)list->num) (t:(real)list))))) tends_num_real
          (real_of_num:num->real)1 [48]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_DIV_ADD_DISTRIB]),4,7,6,20,23,47;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LAST; PRE]),4,7,6,20,23,48;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CLAIM (parse_term "LAST (CONS h t) = LAST t")),4,7,6,20,21,22;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CASES_ON (parse_term "t = []")),4,7,6,8,19;
    0 < (SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)) /\
    ~((LAST:(real)list->real)
      ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
      (real_of_num:num->real)0)
    ==> (\(n:num).
             (real_div:real->real->real)
             ((real_add:real->real->real) (h:real)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(n:num))
             ((poly:(real)list->real->real) (t:(real)list)
             ((real_of_num:num->real)(n:num)))))
             ((real_mul:real->real->real)
              ((LAST:(real)list->real)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list)))
             ((real_pow:real->num->real)
              ((real_of_num:num->real)(n:num))
             ((PRE:num->num)
             ((SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list))))))) tends_num_real
        (real_of_num:num->real)1 [49]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LENGTH; poly]),4,49;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}))]);;

(* }}} *)

let mono_inc = new_definition(
  `mono_inc (f:num -> real) = !(m:num) n. m <= n ==> f m <= f n`);;

let mono_dec = new_definition(
  `mono_dec (f:num -> real) = !(m:num) n. m <= n ==> f n <= f m`);;

let mono_inc_dec = prove_by_refinement(
  `!f. mono f <=> mono_inc f \/ mono_dec f`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:261:4:mono_inc_dec:0", {miz|forall f. mono f <=> mono_inc f \/ mono_dec f by REWRITE_TAC [mono_inc; mono_dec; mono; real_ge];
|miz}))]);;
(* }}} *)

let mono_inc_pow = prove_by_refinement(
 `!k. mono_inc (\n. &n pow k)`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:269:4:mono_inc_pow:0", {miz|!(k:num).
    (mono_inc:(num->real)->bool)
    (\(n:num).
         (real_pow:real->num->real) ((real_of_num:num->real)(n:num))
         (k:num)) [1]
proof
  !(m:num) (n:num).
      (m:num) <= (n:num)
      ==> (real_le:real->real->bool)
          ((real_pow:real->num->real) ((real_of_num:num->real)(m:num))
          0)
          ((real_pow:real->num->real) ((real_of_num:num->real)(n:num))
          0) [2] by REWRITE_TAC [real_pow; REAL_LE_REFL];
  !(k:num).
      (!(m:num) (n:num).
           (m:num) <= (n:num)
           ==> (real_le:real->real->bool)
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(m:num))
               (k:num))
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               (k:num)))
      ==> (!(m:num) (n:num).
               (m:num) <= (n:num)
               ==> (real_le:real->real->bool)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(m:num))
                   ((SUC:num->num) (k:num)))
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(n:num))
                   ((SUC:num->num) (k:num)))) [3]
  proof
    let k be num;
    assume !(m:num) (n:num).
               (m:num) <= (n:num)
               ==> (real_le:real->real->bool)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(m:num))
                   (k:num))
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(n:num))
                   (k:num)) [4];
    !(m:num) (n:num).
        (m:num) <= (n:num)
        ==> (real_le:real->real->bool)
            ((real_mul:real->real->real)
             ((real_of_num:num->real)(m:num))
            ((real_pow:real->num->real)
             ((real_of_num:num->real)(m:num))
            (k:num)))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_pow:real->num->real)
             ((real_of_num:num->real)(n:num))
            (k:num))) [5]
    proof
      let m be num;
      !(n:num).
          (m:num) <= (n:num)
          ==> (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((real_of_num:num->real)(m:num))
              ((real_pow:real->num->real)
               ((real_of_num:num->real)(m:num))
              (k:num)))
              ((real_mul:real->real->real)
               ((real_of_num:num->real)(n:num))
              ((real_pow:real->num->real)
               ((real_of_num:num->real)(n:num))
              (k:num))) [6]
      proof
        let n be num;
        (m:num) <= (n:num)
        ==> (real_le:real->real->bool)
            ((real_pow:real->num->real)
             ((real_of_num:num->real)(m:num))
            (k:num))
            ((real_pow:real->num->real)
             ((real_of_num:num->real)(n:num))
            (k:num))
        ==> (real_le:real->real->bool)
            ((real_mul:real->real->real)
             ((real_of_num:num->real)(m:num))
            ((real_pow:real->num->real)
             ((real_of_num:num->real)(m:num))
            (k:num)))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)(n:num))
            ((real_pow:real->num->real)
             ((real_of_num:num->real)(n:num))
            (k:num))) [7]
        proof
          assume (m:num) <= (n:num) [8];
          assume (real_le:real->real->bool)
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(m:num))
                 (k:num))
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(n:num))
                 (k:num)) [9];
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)(m:num)) [10]
            by MIZ3_HOL_CONTEXT [""; ""] (MATCH_ACCEPT_TAC REAL_NUM_LE_0),9,8;
          (real_le:real->real->bool) ((real_of_num:num->real)(m:num))
          ((real_of_num:num->real)(n:num)) [11]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [REAL_LE]),9,8;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_pow:real->num->real) ((real_of_num:num->real)(m:num))
          (k:num)) [12]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_POW_LE),9,8,10;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)(m:num)) /\
          (real_le:real->real->bool) ((real_of_num:num->real)(m:num))
          ((real_of_num:num->real)(n:num)) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_pow:real->num->real) ((real_of_num:num->real)(m:num))
          (k:num)) /\
          (real_le:real->real->bool)
          ((real_pow:real->num->real) ((real_of_num:num->real)(m:num))
          (k:num))
          ((real_pow:real->num->real) ((real_of_num:num->real)(n:num))
          (k:num)) [13]
            by MIZ3_HOL_BRANCHES [""; ""] 4 (REPEAT STRIP_TAC),9,8,10,11,12,9;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),9,8,13;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (fun x -> then_ (RULE_ASSUM_TAC (fun y -> MATCH_MP y x)) (ASSUME_TAC x))),4,7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),4,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [real_pow; REAL_LE_REFL]),4,5;
  !(k:num) (m:num) (n:num).
      (m:num) <= (n:num)
      ==> (real_le:real->real->bool)
          ((real_pow:real->num->real) ((real_of_num:num->real)(m:num))
          (k:num))
          ((real_pow:real->num->real) ((real_of_num:num->real)(n:num))
          (k:num)) [14] by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [mono_inc]),14;
|miz}))]);;

(* }}} *)

let mono_inc_pow_const = prove_by_refinement(
 `!k c. &0 < c ==> mono_inc (\n. c * &n pow k)`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:289:4:mono_inc_pow_const:0", {miz|!(k:num) (c:real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
    ==> (mono_inc:(num->real)->bool)
        (\(n:num).
             (real_mul:real->real->real) (c:real)
             ((real_pow:real->num->real)
              ((real_of_num:num->real)(n:num))
             (k:num))) [1]
proof
  !(m:num) (n:num) (k:num) (c:real).
      (m:num) <= (n:num)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (c:real)
      ==> (real_le:real->real->bool)
          ((real_mul:real->real->real) (c:real)
          ((real_pow:real->num->real) ((real_of_num:num->real)(m:num))
          (k:num)))
          ((real_mul:real->real->real) (c:real)
          ((real_pow:real->num->real) ((real_of_num:num->real)(n:num))
          (k:num))) [2]
  proof
    let m n k be num;
    let c be real;
    assume (m:num) <= (n:num) [3];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (c:real) [4];
    (real_le:real->real->bool) ((real_of_num:num->real)0) (c:real) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [REAL_LT_LE]),4,3;
    (real_le:real->real->bool) (c:real) (c:real) [6]
      by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),4,3;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_of_num:num->real)(m:num)) [7]
      by MIZ3_HOL_CONTEXT [""; ""] (MATCH_ACCEPT_TAC REAL_NUM_LE_0),4,3;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_pow:real->num->real) ((real_of_num:num->real)(m:num))
    (k:num)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_POW_LE),4,3,7;
    (real_le:real->real->bool)
    ((real_pow:real->num->real) ((real_of_num:num->real)(m:num))
    (k:num))
    ((real_pow:real->num->real) ((real_of_num:num->real)(n:num))
    (k:num)) [9]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [mono_inc_pow; mono_inc]),4,3;
    (real_le:real->real->bool) ((real_of_num:num->real)0) (c:real) /\
    (real_le:real->real->bool) (c:real) (c:real) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_pow:real->num->real) ((real_of_num:num->real)(m:num))
    (k:num)) /\
    (real_le:real->real->bool)
    ((real_pow:real->num->real) ((real_of_num:num->real)(m:num))
    (k:num))
    ((real_pow:real->num->real) ((real_of_num:num->real)(n:num))
    (k:num)) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 4 (REPEAT STRIP_TAC),4,3,5,6,8,9;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),4,3,10;
  !(k:num) (c:real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
      ==> (!(m:num) (n:num).
               (m:num) <= (n:num)
               ==> (real_le:real->real->bool)
                   ((real_mul:real->real->real) (c:real)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(m:num))
                   (k:num)))
                   ((real_mul:real->real->real) (c:real)
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(n:num))
                   (k:num)))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [mono_inc]),11;
|miz}))]);;

(* }}} *)

(* ---------------------------------------------------------------------- *)
(*  Unbounded sequences                                                   *)
(* ---------------------------------------------------------------------- *)

let mono_unbounded_above = new_definition(
 `mono_unbounded_above (f:num -> real) = !c. ?N. !n. N <= n ==> c < f n`);;

let mono_unbounded_below = new_definition(
 `mono_unbounded_below (f:num -> real) = !c. ?N. !n. N <= n ==> f n < c`);;

let mono_unbounded_above_pos = prove_by_refinement(
 `mono_unbounded_above (f:num -> real) = !c. &0 <= c ==> ?N. !n. N <= n ==> c < f n`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:317:4:mono_unbounded_above_pos:0", {miz|parameter f be num->real;
(mono_unbounded_above:(num->real)->bool) (f:num->real) =
(!(c:real).
     (real_le:real->real->bool) ((real_of_num:num->real)0) (c:real)
     ==> (?(N:num).
              !(n:num).
                  (N:num) <= (n:num)
                  ==> (real_lt:real->real->bool) (c:real)
                      ((f:num->real) (n:num)))) [1]
proof
  (!(c:real).
       ?(N:num).
           !(n:num).
               (N:num) <= (n:num)
               ==> (real_lt:real->real->bool) (c:real)
                   ((f:num->real) (n:num)))
  ==> (!(c:real).
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (c:real)
           ==> (?(N:num).
                    !(n:num).
                        (N:num) <= (n:num)
                        ==> (real_lt:real->real->bool) (c:real)
                            ((f:num->real) (n:num)))) [2]
    by ASM_MESON_TAC [];
  !(c:real).
      (!(c:real).
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (c:real)
           ==> (?(N:num).
                    !(n:num).
                        (N:num) <= (n:num)
                        ==> (real_lt:real->real->bool) (c:real)
                            ((f:num->real) (n:num))))
      ==> (?(N:num).
               !(n:num).
                   (N:num) <= (n:num)
                   ==> (real_lt:real->real->bool) (c:real)
                       ((f:num->real) (n:num))) [3]
  proof
    let c be real;
    assume !(c:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (c:real)
               ==> (?(N:num).
                        !(n:num).
                            (N:num) <= (n:num)
                            ==> (real_lt:real->real->bool) (c:real)
                                ((f:num->real) (n:num))) [4];
    ((real_le:real->real->bool) ((real_of_num:num->real)0)
     ((real_abs:real->real) (c:real))
     ==> (?(N:num).
              !(n:num).
                  (N:num) <= (n:num)
                  ==> (real_lt:real->real->bool)
                      ((real_abs:real->real) (c:real))
                      ((f:num->real) (n:num))))
    ==> (?(N:num).
             !(n:num).
                 (N:num) <= (n:num)
                 ==> (real_lt:real->real->bool) (c:real)
                     ((f:num->real) (n:num))) [5]
    proof
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((real_abs:real->real) (c:real))
             ==> (?(N:num).
                      !(n:num).
                          (N:num) <= (n:num)
                          ==> (real_lt:real->real->bool)
                              ((real_abs:real->real) (c:real))
                              ((f:num->real) (n:num))) [6];
      !(N:num).
          (!(n:num).
               (N:num) <= (n:num)
               ==> (real_lt:real->real->bool)
                   ((real_abs:real->real) (c:real))
                   ((f:num->real) (n:num)))
          ==> (?(N:num).
                   !(n:num).
                       (N:num) <= (n:num)
                       ==> (real_lt:real->real->bool) (c:real)
                           ((f:num->real) (n:num))) [7]
      proof
        let N be num;
        assume !(n:num).
                   (N:num) <= (n:num)
                   ==> (real_lt:real->real->bool)
                       ((real_abs:real->real) (c:real))
                       ((f:num->real) (n:num)) [8];
        !(n:num).
            (N:num) <= (n:num)
            ==> (real_lt:real->real->bool) (c:real)
                ((f:num->real) (n:num)) [9]
        proof
          let n be num;
          (real_lt:real->real->bool) ((real_abs:real->real) (c:real))
          ((f:num->real) (n:num))
          ==> (real_lt:real->real->bool) (c:real)
              ((f:num->real) (n:num)) [10]
          proof
            assume (real_lt:real->real->bool)
                   ((real_abs:real->real) (c:real))
                   ((f:num->real) (n:num)) [11];
          qed
            by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [ABS_LE; REAL_LET_TRANS]),11;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (fun x -> POP_ASSUM (fun y -> ASSUME_TAC (MATCH_MP y x)))),8,10;
      qed by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "N")),8,9;
      (?(N:num).
           !(n:num).
               (N:num) <= (n:num)
               ==> (real_lt:real->real->bool)
                   ((real_abs:real->real) (c:real))
                   ((f:num->real) (n:num)))
      ==> (?(N:num).
               !(n:num).
                   (N:num) <= (n:num)
                   ==> (real_lt:real->real->bool) (c:real)
                       ((f:num->real) (n:num))) [12]
        by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) MP_TAC (C MATCH_MP (ISPEC (parse_term "c:real") ABS_POS)))),6,12;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) ASSUME_TAC (ISPEC (parse_term "abs c")))),4,5;
  (!(c:real).
       (real_le:real->real->bool) ((real_of_num:num->real)0) (c:real)
       ==> (?(N:num).
                !(n:num).
                    (N:num) <= (n:num)
                    ==> (real_lt:real->real->bool) (c:real)
                        ((f:num->real) (n:num))))
  ==> (!(c:real).
           ?(N:num).
               !(n:num).
                   (N:num) <= (n:num)
                   ==> (real_lt:real->real->bool) (c:real)
                       ((f:num->real) (n:num))) [13]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),3;
  (!(c:real).
       ?(N:num).
           !(n:num).
               (N:num) <= (n:num)
               ==> (real_lt:real->real->bool) (c:real)
                   ((f:num->real) (n:num))) =
  (!(c:real).
       (real_le:real->real->bool) ((real_of_num:num->real)0) (c:real)
       ==> (?(N:num).
                !(n:num).
                    (N:num) <= (n:num)
                    ==> (real_lt:real->real->bool) (c:real)
                        ((f:num->real) (n:num)))) [14]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,13;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [mono_unbounded_above]),14;
|miz}))]);;
(* }}} *)

let mono_unbounded_below_neg = prove_by_refinement(
 `mono_unbounded_below (f:num -> real) = !c. c <= &0 ==> ?N. !n. N <= n ==> f n < c`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:334:4:mono_unbounded_below_neg:0", {miz|parameter f be num->real;
(mono_unbounded_below:(num->real)->bool) (f:num->real) =
(!(c:real).
     (real_le:real->real->bool) (c:real) ((real_of_num:num->real)0)
     ==> (?(N:num).
              !(n:num).
                  (N:num) <= (n:num)
                  ==> (real_lt:real->real->bool)
                      ((f:num->real) (n:num))
                      (c:real))) [1]
proof
  (!(c:real).
       ?(N:num).
           !(n:num).
               (N:num) <= (n:num)
               ==> (real_lt:real->real->bool) ((f:num->real) (n:num))
                   (c:real))
  ==> (!(c:real).
           (real_le:real->real->bool) (c:real)
           ((real_of_num:num->real)0)
           ==> (?(N:num).
                    !(n:num).
                        (N:num) <= (n:num)
                        ==> (real_lt:real->real->bool)
                            ((f:num->real) (n:num))
                            (c:real))) [2] by ASM_MESON_TAC [];
  !(c:real).
      (!(c:real).
           (real_le:real->real->bool) (c:real)
           ((real_of_num:num->real)0)
           ==> (?(N:num).
                    !(n:num).
                        (N:num) <= (n:num)
                        ==> (real_lt:real->real->bool)
                            ((f:num->real) (n:num))
                            (c:real)))
      ==> (?(N:num).
               !(n:num).
                   (N:num) <= (n:num)
                   ==> (real_lt:real->real->bool)
                       ((f:num->real) (n:num))
                       (c:real)) [3]
  proof
    let c be real;
    assume !(c:real).
               (real_le:real->real->bool) (c:real)
               ((real_of_num:num->real)0)
               ==> (?(N:num).
                        !(n:num).
                            (N:num) <= (n:num)
                            ==> (real_lt:real->real->bool)
                                ((f:num->real) (n:num))
                                (c:real)) [4];
    ((real_le:real->real->bool)
     ((real_neg:real->real) ((real_abs:real->real) (c:real)))
     ((real_of_num:num->real)0)
     ==> (?(N:num).
              !(n:num).
                  (N:num) <= (n:num)
                  ==> (real_lt:real->real->bool)
                      ((f:num->real) (n:num))
                      ((real_neg:real->real)
                      ((real_abs:real->real) (c:real)))))
    ==> (?(N:num).
             !(n:num).
                 (N:num) <= (n:num)
                 ==> (real_lt:real->real->bool) ((f:num->real) (n:num))
                     (c:real)) [5]
    proof
      assume (real_le:real->real->bool)
             ((real_neg:real->real) ((real_abs:real->real) (c:real)))
             ((real_of_num:num->real)0)
             ==> (?(N:num).
                      !(n:num).
                          (N:num) <= (n:num)
                          ==> (real_lt:real->real->bool)
                              ((f:num->real) (n:num))
                              ((real_neg:real->real)
                              ((real_abs:real->real) (c:real)))) [6];
      !(N:num).
          (!(n:num).
               (N:num) <= (n:num)
               ==> (real_lt:real->real->bool) ((f:num->real) (n:num))
                   ((real_neg:real->real)
                   ((real_abs:real->real) (c:real))))
          ==> (?(N:num).
                   !(n:num).
                       (N:num) <= (n:num)
                       ==> (real_lt:real->real->bool)
                           ((f:num->real) (n:num))
                           (c:real)) [7]
      proof
        let N be num;
        assume !(n:num).
                   (N:num) <= (n:num)
                   ==> (real_lt:real->real->bool)
                       ((f:num->real) (n:num))
                       ((real_neg:real->real)
                       ((real_abs:real->real) (c:real))) [8];
        !(n:num).
            (N:num) <= (n:num)
            ==> (real_lt:real->real->bool) ((f:num->real) (n:num))
                (c:real) [9]
        proof
          let n be num;
          (real_lt:real->real->bool) ((f:num->real) (n:num))
          ((real_neg:real->real) ((real_abs:real->real) (c:real)))
          ==> (real_lt:real->real->bool) ((f:num->real) (n:num))
              (c:real) [10]
          proof
            assume (real_lt:real->real->bool) ((f:num->real) (n:num))
                   ((real_neg:real->real) ((real_abs:real->real) (c:real))) [11];
            (real_lt:real->real->bool) ((f:num->real) (n:num))
            ((real_neg:real->real) ((real_abs:real->real) (c:real)))
            ==> (real_lt:real->real->bool) ((f:num->real) (n:num))
                (c:real) [12] from REAL_ARITH_TAC;
          qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),11,12;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (fun x -> POP_ASSUM (fun y -> ASSUME_TAC (MATCH_MP y x)))),8,10;
      qed by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "N")),8,9;
      (?(N:num).
           !(n:num).
               (N:num) <= (n:num)
               ==> (real_lt:real->real->bool) ((f:num->real) (n:num))
                   ((real_neg:real->real)
                   ((real_abs:real->real) (c:real))))
      ==> (?(N:num).
               !(n:num).
                   (N:num) <= (n:num)
                   ==> (real_lt:real->real->bool)
                       ((f:num->real) (n:num))
                       (c:real)) [13]
        by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),7;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) MP_TAC (C MATCH_MP (ISPEC (parse_term "c:real") NEG_ABS)))),6,13;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) ASSUME_TAC (ISPEC (parse_term "-- (abs c)")))),4,5;
  (!(c:real).
       (real_le:real->real->bool) (c:real) ((real_of_num:num->real)0)
       ==> (?(N:num).
                !(n:num).
                    (N:num) <= (n:num)
                    ==> (real_lt:real->real->bool)
                        ((f:num->real) (n:num))
                        (c:real)))
  ==> (!(c:real).
           ?(N:num).
               !(n:num).
                   (N:num) <= (n:num)
                   ==> (real_lt:real->real->bool)
                       ((f:num->real) (n:num))
                       (c:real)) [14]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),3;
  (!(c:real).
       ?(N:num).
           !(n:num).
               (N:num) <= (n:num)
               ==> (real_lt:real->real->bool) ((f:num->real) (n:num))
                   (c:real)) =
  (!(c:real).
       (real_le:real->real->bool) (c:real) ((real_of_num:num->real)0)
       ==> (?(N:num).
                !(n:num).
                    (N:num) <= (n:num)
                    ==> (real_lt:real->real->bool)
                        ((f:num->real) (n:num))
                        (c:real))) [15]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,14;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [mono_unbounded_below]),15;
|miz}))]);;
(* }}} *)

let mua_quotient_limit = prove_by_refinement(
 `!k f g. &0 < k /\ (\n. f n / g n) --> k /\ mono_unbounded_above g
    ==> mono_unbounded_above f`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:351:4:mua_quotient_limit:0", {miz|!(k:real) (f:num->real) 
    (g:num->real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (k:real) /\
    (\(n:num).
         (real_div:real->real->real) ((f:num->real) (n:num))
         ((g:num->real) (n:num))) tends_num_real
    (k:real) /\
    (mono_unbounded_above:(num->real)->bool) (g:num->real)
    ==> (mono_unbounded_above:(num->real)->bool) (f:num->real) [1]
proof
  !(k:real) (g:num->real) 
      (f:num->real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (k:real)
      ==> (!(e:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (e:real)
               ==> 
               (?(N:num).
                !(n:num).
                (n:num) >= (N:num)
                ==> 
                (real_lt:real->real->bool)
                (
                (real_abs:real->real)
                (
                (real_sub:real->real->real)
                (
                (real_div:real->real->real) ((f:num->real) (n:num))
                ((g:num->real) (n:num)))
                (k:real)))
                (e:real)))
      ==> (!(c:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (c:real)
               ==> 
               (?(N:num).
                !(n:num).
                (N:num) <= (n:num)
                ==> 
                (real_lt:real->real->bool) (c:real)
                ((g:num->real) (n:num))))
      ==> (!(c:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (c:real)
               ==> 
               (?(N:num).
                !(n:num).
                (N:num) <= (n:num)
                ==> 
                (real_lt:real->real->bool) (c:real)
                ((f:num->real) (n:num)))) [2]
  proof
    let k be real;
    let g f be num->real;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (k:real)
    ==> (!(e:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real)
             ==> (?(N:num).
                  !(n:num).
                  (n:num) >= (N:num)
                  ==> 
                  (real_lt:real->real->bool)
                  (
                  (real_abs:real->real)
                  (
                  (real_sub:real->real->real)
                  (
                  (real_div:real->real->real) ((f:num->real) (n:num))
                  ((g:num->real) (n:num)))
                  (k:real)))
                  (e:real)))
    ==> (!(c:real).
             (real_le:real->real->bool) ((real_of_num:num->real)0)
             (c:real)
             ==> (?(N:num).
                  !(n:num).
                  (N:num) <= (n:num)
                  ==> 
                  (real_lt:real->real->bool) (c:real)
                  ((g:num->real) (n:num))))
    ==> (!(c:real).
             (real_le:real->real->bool) ((real_of_num:num->real)0)
             (c:real)
             ==> (?(N:num).
                  !(n:num).
                  (N:num) <= (n:num)
                  ==> 
                  (real_lt:real->real->bool) (c:real)
                  ((f:num->real) (n:num)))) [3]
    proof
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (k:real) [4];
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (k:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_div:real->real->real) (k:real)
          ((real_of_num:num->real)2)) [5] from REAL_ARITH_TAC;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_div:real->real->real) (k:real) ((real_of_num:num->real)2)) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),4,5;
      (?(N:num).
           !(n:num).
               (n:num) >= (N:num)
               ==> (real_lt:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real)
                    (
                    (real_div:real->real->real)
                    ((f:num->real) (n:num))
                    ((g:num->real) (n:num)))
                   (k:real)))
                   ((real_div:real->real->real) (k:real)
                   ((real_of_num:num->real)2)))
      ==> (!(c:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (c:real)
               ==> (?(N:num).
                    !(n:num).
                    (N:num) <= (n:num)
                    ==> 
                    (real_lt:real->real->bool) (c:real)
                    ((g:num->real) (n:num))))
      ==> (!(c:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (c:real)
               ==> (?(N:num).
                    !(n:num).
                    (N:num) <= (n:num)
                    ==> 
                    (real_lt:real->real->bool) (c:real)
                    ((f:num->real) (n:num)))) [7]
      proof
        assume ?(N:num).
                   !(n:num).
                       (n:num) >= (N:num)
                       ==> (real_lt:real->real->bool)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real)
                            ((real_div:real->real->real)
                             ((f:num->real) (n:num))
                            ((g:num->real) (n:num)))
                           (k:real)))
                           ((real_div:real->real->real) (k:real)
                           ((real_of_num:num->real)2)) [8];
        !(M:num).
            (!(n:num).
                 (n:num) >= (M:num)
                 ==> (real_lt:real->real->bool)
                     ((real_abs:real->real)
                     ((real_sub:real->real->real)
                      (
                      (real_div:real->real->real)
                      ((f:num->real) (n:num))
                      ((g:num->real) (n:num)))
                     (k:real)))
                     ((real_div:real->real->real) (k:real)
                     ((real_of_num:num->real)2)))
            ==> (!(c:real).
                     (real_le:real->real->bool)
                     ((real_of_num:num->real)0)
                     (c:real)
                     ==> 
                     (?(N:num).
                      !(n:num).
                      (N:num) <= (n:num)
                      ==> 
                      (real_lt:real->real->bool) (c:real)
                      ((g:num->real) (n:num))))
            ==> (!(c:real).
                     (real_le:real->real->bool)
                     ((real_of_num:num->real)0)
                     (c:real)
                     ==> 
                     (?(N:num).
                      !(n:num).
                      (N:num) <= (n:num)
                      ==> 
                      (real_lt:real->real->bool) (c:real)
                      ((f:num->real) (n:num)))) [9]
        proof
          let M be num;
          assume !(n:num).
                     (n:num) >= (M:num)
                     ==> (real_lt:real->real->bool)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real)
                          ((real_div:real->real->real)
                           ((f:num->real) (n:num))
                          ((g:num->real) (n:num)))
                         (k:real)))
                         ((real_div:real->real->real) (k:real)
                         ((real_of_num:num->real)2)) [10];
          (!(c:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (c:real)
               ==> (?(N:num).
                        !(n:num).
                        (N:num) <= (n:num)
                        ==> 
                        (real_lt:real->real->bool) (c:real)
                        ((g:num->real) (n:num))))
          ==> (!(c:real).
                   (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   (c:real)
                   ==> (?(N:num).
                        !(n:num).
                        (N:num) <= (n:num)
                        ==> 
                        (real_lt:real->real->bool) (c:real)
                        ((f:num->real) (n:num)))) [11]
          proof
            assume !(c:real).
                       (real_le:real->real->bool)
                       ((real_of_num:num->real)0)
                       (c:real)
                       ==> (?(N:num).
                                !(n:num).
                                 (N:num) <= (n:num)
                                 ==> 
                                 (real_lt:real->real->bool) (c:real)
                                 ((g:num->real) (n:num))) [12];
            !(d:real).
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                (d:real)
                ==> (?(N:num).
                         !(n:num).
                          (N:num) <= (n:num)
                          ==> 
                          (real_lt:real->real->bool) (d:real)
                          ((f:num->real) (n:num))) [13]
            proof
              let d be real;
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              (d:real)
              ==> (?(N:num).
                       !(n:num).
                           (N:num) <= (n:num)
                           ==> 
                           (real_lt:real->real->bool) (d:real)
                           ((f:num->real) (n:num))) [14]
              proof
                assume (real_le:real->real->bool)
                       ((real_of_num:num->real)0)
                       (d:real) [15];
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_of_num:num->real)2) [16]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),4,10,12,15;
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                (k:real) [17]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [REAL_LT_LE]),4,10,12,15;
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                (d:real) /\
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                (k:real) [18]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),4,10,12,15,15,17;
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_div:real->real->real) (d:real) (k:real)) [19]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_DIV),4,10,12,15,18;
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_of_num:num->real)2) /\
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_div:real->real->real) (d:real) (k:real)) [20]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),4,10,12,15,16,19;
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_div:real->real->real) (d:real) (k:real))) [21]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL),4,10,12,15,20;
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_mul:real->real->real) ((real_of_num:num->real)2)
                ((real_div:real->real->real) (d:real) (k:real)))
                ==> (?(N:num).
                         !(n:num).
                             (N:num) <= (n:num)
                             ==> 
                             (real_lt:real->real->bool) (d:real)
                             ((f:num->real) (n:num))) [22]
                proof
                  assume (real_le:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_mul:real->real->real)
                          ((real_of_num:num->real)2)
                         ((real_div:real->real->real) (d:real)
                         (k:real))) [23];
                  !(K:num).
                      (!(n:num).
                           (K:num) <= (n:num)
                           ==> (real_lt:real->real->bool)
                               ((real_mul:real->real->real)
                                ((real_of_num:num->real)2)
                               ((real_div:real->real->real) (d:real)
                               (k:real)))
                               ((g:num->real) (n:num)))
                      ==> (?(N:num).
                               !(n:num).
                                (N:num) <= (n:num)
                                ==> 
                                (real_lt:real->real->bool) (d:real)
                                ((f:num->real) (n:num))) [24]
                  proof
                    let K be num;
                    assume !(n:num).
                               (K:num) <= (n:num)
                               ==> (real_lt:real->real->bool)
                                   ((real_mul:real->real->real)
                                    ((real_of_num:num->real)2)
                                   ((real_div:real->real->real)
                                    (d:real)
                                   (k:real)))
                                   ((g:num->real) (n:num)) [25];
                    !(n:num).
                        (nmax:num->num->num) (M:num) (K:num) <= (n:num)
                        ==> (real_lt:real->real->bool) (d:real)
                            ((f:num->real) (n:num)) [26]
                    proof
                      let n be num;
                      assume (nmax:num->num->num) (M:num) (K:num) <=
                             (n:num) [27];
                      (M:num) <= (K:num)
                      ==> (K:num) <= (n:num)
                      ==> (M:num) <= (n:num) /\ (K:num) <= (n:num) [28]
                      proof
                        assume (M:num) <= (K:num) [29];
                        (M:num) <= (K:num)
                        ==> (K:num) <= (n:num)
                        ==> (M:num) <= (n:num) /\ (K:num) <= (n:num) [30]
                          by MIZ3_HOL_CONTEXT ["Z-4"; "Z-3"; "Z-1"; "Z-0"; ""] (ARITH_TAC),4,10,15,23,25;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-1"; "Z-0"; ""; ""] 1 (POP_ASSUM MP_TAC),4,10,15,23,25,29,30;
                      ~((M:num) <= (K:num))
                      ==> (M:num) <= (n:num)
                      ==> (M:num) <= (n:num) /\ (K:num) <= (n:num) [31]
                      proof
                        assume ~((M:num) <= (K:num)) [32];
                        ~((M:num) <= (K:num))
                        ==> (M:num) <= (n:num)
                        ==> (M:num) <= (n:num) /\ (K:num) <= (n:num) [33]
                          by MIZ3_HOL_CONTEXT ["Z-4"; "Z-3"; "Z-1"; "Z-0"; ""] (ARITH_TAC),4,10,15,23,25;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-1"; "Z-0"; ""; ""] 1 (POP_ASSUM MP_TAC),4,10,15,23,25,32,33;
                      (if (M:num) <= (K:num) then (K:num) else (M:num)) <=
                      (n:num)
                      ==> (M:num) <= (n:num) /\ (K:num) <= (n:num) [34]
                        by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-1"; "Z-0"; ""] 2 (COND_CASES_TAC),4,10,15,23,25,28,31;
                      (nmax:num->num->num) (M:num) (K:num) <= (n:num)
                      ==> (M:num) <= (n:num) /\ (K:num) <= (n:num) [35]
                        by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-1"; "Z-0"; ""] 1 (REWRITE_TAC [nmax]),4,10,15,23,25,34;
                      (M:num) <= (n:num) /\ (K:num) <= (n:num) [36]
                        by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-1"; "Z-0"; ""; ""] 1 (POP_ASSUM MP_TAC),4,10,15,23,25,27,35;
                      (K:num) <= (n:num)
                      ==> (M:num) <= (n:num)
                      ==> (real_lt:real->real->bool) (d:real)
                          ((f:num->real) (n:num)) [37]
                      proof
                        assume (K:num) <= (n:num) [38];
                        assume (M:num) <= (n:num) [39];
                        (K:num) <= (n:num)
                        ==> (M:num) <= (n:num)
                        ==> (nmax:num->num->num) (M:num) (K:num) <=
                            (n:num)
                        ==> (!(n:num).
                                 (K:num) <= (n:num)
                                 ==> (real_lt:real->real->bool)
                                     ((real_mul:real->real->real)
                                      ((real_of_num:num->real)2)
                                     ((real_div:real->real->real)
                                      (d:real)
                                     (k:real)))
                                     ((g:num->real) (n:num)))
                        ==> (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_mul:real->real->real)
                             ((real_of_num:num->real)2)
                            ((real_div:real->real->real) (d:real)
                            (k:real)))
                        ==> (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            (d:real)
                        ==> (!(n:num).
                                 (M:num) <= (n:num)
                                 ==> (real_lt:real->real->bool)
                                     ((real_abs:real->real)
                                     ((real_sub:real->real->real)
                                      (
                                      (real_div:real->real->real)
                                      ((f:num->real) (n:num))
                                      ((g:num->real) (n:num)))
                                     (k:real)))
                                     ((real_div:real->real->real)
                                      (k:real)
                                     ((real_of_num:num->real)2)))
                        ==> (real_lt:real->real->bool) (d:real)
                            ((f:num->real) (n:num)) [40]
                        proof
                          assume (K:num) <= (n:num) [41];
                          assume (M:num) <= (n:num) [42];
                          assume (nmax:num->num->num) (M:num) (K:num) <=
                                 (n:num) [43];
                          assume !(n:num).
                                     (K:num) <= (n:num)
                                     ==> (real_lt:real->real->bool)
                                         ((real_mul:real->real->real)
                                          ((real_of_num:num->real)2)
                                         ((real_div:real->real->real)
                                          (d:real)
                                         (k:real)))
                                         ((g:num->real) (n:num)) [44];
                          assume (real_le:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((real_mul:real->real->real)
                                  ((real_of_num:num->real)2)
                                 ((real_div:real->real->real) (d:real)
                                 (k:real))) [45];
                          assume (real_le:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 (d:real) [46];
                          assume !(n:num).
                                     (M:num) <= (n:num)
                                     ==> (real_lt:real->real->bool)
                                         ((real_abs:real->real)
                                         ((real_sub:real->real->real)
                                          ((real_div:real->real->real)
                                           ((f:num->real) (n:num))
                                          ((g:num->real) (n:num)))
                                         (k:real)))
                                         ((real_div:real->real->real)
                                          (k:real)
                                         ((real_of_num:num->real)2)) [47];
                          (real_lt:real->real->bool)
                          ((real_mul:real->real->real)
                           ((real_of_num:num->real)2)
                          ((real_div:real->real->real) (d:real)
                          (k:real)))
                          ((g:num->real) (n:num))
                          ==> (real_lt:real->real->bool) (d:real)
                              ((f:num->real) (n:num)) [48]
                          proof
                            assume (real_lt:real->real->bool)
                                   ((real_mul:real->real->real)
                                    ((real_of_num:num->real)2)
                                   ((real_div:real->real->real)
                                    (d:real)
                                   (k:real)))
                                   ((g:num->real) (n:num)) [49];
                            (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real)
                             ((real_div:real->real->real)
                              ((f:num->real) (n:num))
                             ((g:num->real) (n:num)))
                            (k:real)))
                            ((real_div:real->real->real) (k:real)
                            ((real_of_num:num->real)2))
                            ==> (real_lt:real->real->bool) (d:real)
                                ((f:num->real) (n:num)) [50]
                            proof
                              assume (real_lt:real->real->bool)
                                     ((real_abs:real->real)
                                     ((real_sub:real->real->real)
                                      ((real_div:real->real->real)
                                       ((f:num->real) (n:num))
                                      ((g:num->real) (n:num)))
                                     (k:real)))
                                     ((real_div:real->real->real)
                                      (k:real)
                                     ((real_of_num:num->real)2)) [51];
                              (real_lt:real->real->bool)
                              ((real_abs:real->real)
                              ((real_sub:real->real->real)
                               ((real_mul:real->real->real)
                                ((f:num->real) (n:num))
                               ((real_inv:real->real)
                               ((g:num->real) (n:num))))
                              (k:real)))
                              ((real_mul:real->real->real) (k:real)
                              ((real_inv:real->real)
                              ((real_of_num:num->real)2)))
                              ==> (real_lt:real->real->bool)
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)2)
                                  ((real_mul:real->real->real) (d:real)
                                  ((real_inv:real->real) (k:real))))
                                  ((g:num->real) (n:num))
                              ==> (nmax:num->num->num) (M:num) (K:num) <=
                                  (n:num)
                              ==> (real_le:real->real->bool)
                                  ((real_of_num:num->real)0)
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)2)
                                  ((real_mul:real->real->real) (d:real)
                                  ((real_inv:real->real) (k:real))))
                              ==> (real_lt:real->real->bool) (d:real)
                                  ((f:num->real) (n:num)) [52]
                              proof
                                assume (real_lt:real->real->bool)
                                       ((real_abs:real->real)
                                       ((real_sub:real->real->real)
                                        ((real_mul:real->real->real)
                                         ((f:num->real) (n:num))
                                        ((real_inv:real->real)
                                        ((g:num->real) (n:num))))
                                       (k:real)))
                                       ((real_mul:real->real->real)
                                        (k:real)
                                       ((real_inv:real->real)
                                       ((real_of_num:num->real)2))) [53];
                                assume (real_lt:real->real->bool)
                                       ((real_mul:real->real->real)
                                        ((real_of_num:num->real)2)
                                       ((real_mul:real->real->real)
                                        (d:real)
                                       ((real_inv:real->real) (k:real))))
                                       ((g:num->real) (n:num)) [54];
                                assume (nmax:num->num->num) (M:num)
                                       (K:num) <=
                                       (n:num) [55];
                                assume (real_le:real->real->bool)
                                       ((real_of_num:num->real)0)
                                       ((real_mul:real->real->real)
                                        ((real_of_num:num->real)2)
                                       ((real_mul:real->real->real)
                                        (d:real)
                                       ((real_inv:real->real) (k:real)))) [56];
                                (real_le:real->real->bool) (k:real)
                                ((real_mul:real->real->real)
                                 ((f:num->real) (n:num))
                                ((real_inv:real->real)
                                ((g:num->real) (n:num))))
                                ==> (real_lt:real->real->bool) (d:real)
                                    ((f:num->real) (n:num)) [57]
                                proof
                                  assume (real_le:real->real->bool)
                                         (k:real)
                                         ((real_mul:real->real->real)
                                          ((f:num->real) (n:num))
                                         ((real_inv:real->real)
                                         ((g:num->real) (n:num)))) [58];
                                  (real_le:real->real->bool)
                                  ((real_of_num:num->real)0)
                                  (d:real)
                                  ==> (real_le:real->real->bool)
                                      (d:real)
                                      ((real_mul:real->real->real)
                                       ((real_of_num:num->real)2)
                                      (d:real)) [59]
                                    by MIZ3_HOL_CONTEXT ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""] (REAL_ARITH_TAC),4,46,56,55,54,53,58;
                                  (real_le:real->real->bool) (d:real)
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)2)
                                  (d:real)) [60]
                                    by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (USE_THEN "Z-1" MP_TAC),4,46,56,55,54,53,58,59;
                                  (!(y:real) (z:real).
                                       (real_lt:real->real->bool)
                                       (y:real)
                                       (z:real)
                                       ==> (real_lt:real->real->bool)
                                           ((real_mul:real->real->real)
                                            (k:real)
                                           (y:real))
                                           ((real_mul:real->real->real)
                                            (k:real)
                                           (z:real)))
                                  ==> (real_lt:real->real->bool)
                                      ((real_mul:real->real->real)
                                       ((real_of_num:num->real)2)
                                      (d:real))
                                      ((real_mul:real->real->real)
                                       (k:real)
                                      ((g:num->real) (n:num))) [61]
                                  proof
                                    assume !(y:real) (z:real).
                                               (real_lt:real->real->bool)
                                               (y:real)
                                               (z:real)
                                               ==> (real_lt:real->real->bool)
                                                   ((real_mul:real->real->real)
                                                    (k:real)
                                                   (y:real))
                                                   ((real_mul:real->real->real)
                                                    (k:real)
                                                   (z:real)) [62];
                                    (real_lt:real->real->bool)
                                    ((real_mul:real->real->real)
                                     (k:real)
                                    ((real_mul:real->real->real)
                                     ((real_of_num:num->real)2)
                                    ((real_mul:real->real->real)
                                     (d:real)
                                    ((real_inv:real->real) (k:real)))))
                                    ((real_mul:real->real->real)
                                     (k:real)
                                    ((g:num->real) (n:num)))
                                    ==> (real_lt:real->real->bool)
                                        ((real_mul:real->real->real)
                                         ((real_of_num:num->real)2)
                                        (d:real))
                                        ((real_mul:real->real->real)
                                         (k:real)
                                        ((g:num->real) (n:num))) [63]
                                    proof
                                      assume (real_lt:real->real->bool)
                                             ((real_mul:real->real->real)
                                              (k:real)
                                             ((real_mul:real->real->real)
                                              ((real_of_num:num->real)2)
                                             ((real_mul:real->real->real)
                                              (d:real)
                                             ((real_inv:real->real)
                                             (k:real)))))
                                             ((real_mul:real->real->real)
                                              (k:real)
                                             ((g:num->real) (n:num))) [64];
                                      (real_mul:real->real->real)
                                      (k:real)
                                      ((real_mul:real->real->real)
                                       ((real_of_num:num->real)2)
                                      ((real_mul:real->real->real)
                                       (d:real)
                                      ((real_inv:real->real) (k:real)))) =
                                      (real_mul:real->real->real)
                                      ((real_mul:real->real->real)
                                       (k:real)
                                      ((real_inv:real->real) (k:real)))
                                      ((real_mul:real->real->real)
                                       ((real_of_num:num->real)2)
                                      (d:real)) [65]
                                        by MIZ3_HOL_CONTEXT ["Z-4"; "Z-1"; "Z-0"; "Z-7"; "Z-6"; "Z-5"; "Z-3"; ""] (REAL_ARITH_TAC),4,46,56,55,54,53,58,64;
                                      (real_mul:real->real->real)
                                      (k:real)
                                      ((real_inv:real->real) (k:real)) =
                                      (real_of_num:num->real)1 [66]
                                        by MIZ3_HOL_CONTEXT ["Z-4"; "Z-1"; "Z-0"; "Z-7"; "Z-6"; "Z-5"; "Z-3"; ""] (ASM_MESON_TAC [REAL_MUL_RINV; REAL_LT_NZ]),4,46,56,55,54,53,58,64;
                                      (real_mul:real->real->real)
                                      (k:real)
                                      ((real_inv:real->real) (k:real)) =
                                      (real_of_num:num->real)1
                                      ==> (real_mul:real->real->real)
                                          (k:real)
                                          ((real_mul:real->real->real)
                                           ((real_of_num:num->real)2)
                                          ((real_mul:real->real->real)
                                           (d:real)
                                          ((real_inv:real->real)
                                          (k:real)))) =
                                          (real_mul:real->real->real)
                                          ((real_mul:real->real->real)
                                           (k:real)
                                          ((real_inv:real->real)
                                          (k:real)))
                                          ((real_mul:real->real->real)
                                           ((real_of_num:num->real)2)
                                          (d:real))
                                      ==> (real_lt:real->real->bool)
                                          ((real_mul:real->real->real)
                                           ((real_of_num:num->real)2)
                                          (d:real))
                                          ((real_mul:real->real->real)
                                           (k:real)
                                          ((g:num->real) (n:num))) [67]
                                      proof
                                        assume (real_mul:real->real->real)
                                               (k:real)
                                               ((real_inv:real->real)
                                               (k:real)) =
                                               (real_of_num:num->real)1 [68];
                                        (real_mul:real->real->real)
                                        (k:real)
                                        ((real_mul:real->real->real)
                                         ((real_of_num:num->real)2)
                                        ((real_mul:real->real->real)
                                         (d:real)
                                        ((real_inv:real->real)
                                        (k:real)))) =
                                        (real_mul:real->real->real)
                                        ((real_of_num:num->real)2)
                                        (d:real)
                                        ==> (real_lt:real->real->bool)
                                            ((real_mul:real->real->real)
                                             ((real_of_num:num->real)2)
                                            (d:real))
                                            ((real_mul:real->real->real)
                                             (k:real)
                                            ((g:num->real) (n:num))) [69]
                                          by MIZ3_HOL_CONTEXT ["Z-4"; "Z-1"; "Z-0"; "Z-7"; "Z-6"; "Z-5"; "Z-3"; ""; ""] (ASM_MESON_TAC []),4,46,56,55,54,53,58,64,68;
                                      qed
                                        by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; "Z-7"; "Z-6"; "Z-5"; "Z-3"; ""; ""] 1 (ASM_REWRITE_TAC [REAL_MUL_LID]),4,46,56,55,54,53,58,64,68,69;
                                      (real_mul:real->real->real)
                                      (k:real)
                                      ((real_mul:real->real->real)
                                       ((real_of_num:num->real)2)
                                      ((real_mul:real->real->real)
                                       (d:real)
                                      ((real_inv:real->real) (k:real)))) =
                                      (real_mul:real->real->real)
                                      ((real_mul:real->real->real)
                                       (k:real)
                                      ((real_inv:real->real) (k:real)))
                                      ((real_mul:real->real->real)
                                       ((real_of_num:num->real)2)
                                      (d:real))
                                      ==> (real_lt:real->real->bool)
                                          ((real_mul:real->real->real)
                                           ((real_of_num:num->real)2)
                                          (d:real))
                                          ((real_mul:real->real->real)
                                           (k:real)
                                          ((g:num->real) (n:num))) [70]
                                        by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; "Z-7"; "Z-6"; "Z-5"; "Z-3"; ""] 2 (CLAIM (parse_term "k * inv k = &1")),4,46,56,55,54,53,58,64,66,67;
                                    qed
                                      by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; "Z-7"; "Z-6"; "Z-5"; "Z-3"; ""] 2 (CLAIM (parse_term "k * &2 * d * inv k = (k * inv k) * &2 * d")),4,46,56,55,54,53,58,64,65,70;
                                    (real_lt:real->real->bool)
                                    ((real_mul:real->real->real)
                                     ((real_of_num:num->real)2)
                                    (d:real))
                                    ((real_mul:real->real->real)
                                     (k:real)
                                    ((g:num->real) (n:num))) [71]
                                      by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; "Z-7"; "Z-6"; "Z-5"; "Z-3"; "Z-2"] 1 (POP_ASSUM (fun y -> USE_THEN "Z-6" (fun x -> ASSUME_TAC (MATCH_MP y x)))),4,46,56,55,54,53,58,62,63;
                                  qed
                                    by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (LABEL_ALL_TAC),4,46,56,55,54,53,58,62,71;
                                  (real_lt:real->real->bool)
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)2)
                                  (d:real))
                                  ((real_mul:real->real->real) (k:real)
                                  ((g:num->real) (n:num))) [72]
                                    by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (fun x -> ASSUME_TAC (MATCH_MP (REWRITE_RULE [AND_IMP_THM] REAL_LT_LMUL) x))),4,46,56,55,54,53,58,61;
                                  (real_lt:real->real->bool)
                                  ((real_of_num:num->real)0)
                                  ((real_inv:real->real) (k:real)) [73]
                                    by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_INV),4,46,56,55,54,53,58,4;
                                  (real_lt:real->real->bool)
                                  ((real_of_num:num->real)0)
                                  ((real_inv:real->real) (k:real))
                                  ==> (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      ((real_inv:real->real)
                                      ((g:num->real) (n:num))) [74]
                                  proof
                                    assume (real_lt:real->real->bool)
                                           ((real_of_num:num->real)0)
                                           ((real_inv:real->real)
                                           (k:real)) [75];
                                    (real_lt:real->real->bool)
                                    ((real_of_num:num->real)0)
                                    ((g:num->real) (n:num)) [76]
                                      by MIZ3_HOL_CONTEXT ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] (ASM_MESON_TAC (!REAL_REWRITES)),4,46,56,55,54,53,58,75;
                                    (real_lt:real->real->bool)
                                    ((real_of_num:num->real)0)
                                    ((g:num->real) (n:num))
                                    ==> (real_lt:real->real->bool)
                                        ((real_of_num:num->real)0)
                                        ((real_inv:real->real)
                                        ((g:num->real) (n:num))) [77]
                                    proof
                                      assume (real_lt:real->real->bool)
                                             ((real_of_num:num->real)0)
                                             ((g:num->real) (n:num)) [78];
                                    qed
                                      by MIZ3_HOL_CONTEXT ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_LT_INV]),4,46,56,55,54,53,58,75,78;
                                  qed
                                    by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < g n")),4,46,56,55,54,53,58,75,76,77;
                                  (real_lt:real->real->bool)
                                  ((real_of_num:num->real)0)
                                  ((real_inv:real->real)
                                  ((g:num->real) (n:num))) [79]
                                    by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < inv k")),4,46,56,55,54,53,58,73,74;
                                  (real_lt:real->real->bool)
                                  ((real_of_num:num->real)0)
                                  ((real_inv:real->real)
                                  ((g:num->real) (n:num)))
                                  ==> (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      ((real_inv:real->real)
                                      ((g:num->real) (n:num))) /\
                                      (real_le:real->real->bool)
                                      ((real_mul:real->real->real)
                                       (k:real)
                                      ((real_mul:real->real->real)
                                       ((g:num->real) (n:num))
                                      ((real_inv:real->real)
                                      ((g:num->real) (n:num)))))
                                      ((real_mul:real->real->real)
                                       ((f:num->real) (n:num))
                                      ((real_inv:real->real)
                                      ((g:num->real) (n:num)))) [80]
                                  proof
                                    assume (real_lt:real->real->bool)
                                           ((real_of_num:num->real)0)
                                           ((real_inv:real->real)
                                           ((g:num->real) (n:num))) [81];
                                    (real_mul:real->real->real)
                                    ((g:num->real) (n:num))
                                    ((real_inv:real->real)
                                    ((g:num->real) (n:num))) =
                                    (real_of_num:num->real)1 [82]
                                      by MIZ3_HOL_CONTEXT ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_MUL_RINV; REAL_LT_NZ; REAL_LT_INV_EQ]),4,46,56,55,54,53,58,81;
                                    (real_le:real->real->bool)
                                    ((real_mul:real->real->real)
                                     (k:real)
                                    ((real_of_num:num->real)1))
                                    ((real_mul:real->real->real)
                                     ((f:num->real) (n:num))
                                    ((real_inv:real->real)
                                    ((g:num->real) (n:num)))) [83]
                                      by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_RID]),4,46,56,55,54,53,58,81,58;
                                    (real_mul:real->real->real)
                                    ((g:num->real) (n:num))
                                    ((real_inv:real->real)
                                    ((g:num->real) (n:num))) =
                                    (real_of_num:num->real)1
                                    ==> (real_le:real->real->bool)
                                        ((real_mul:real->real->real)
                                         (k:real)
                                        ((real_mul:real->real->real)
                                         ((g:num->real) (n:num))
                                        ((real_inv:real->real)
                                        ((g:num->real) (n:num)))))
                                        ((real_mul:real->real->real)
                                         ((f:num->real) (n:num))
                                        ((real_inv:real->real)
                                        ((g:num->real) (n:num)))) [84]
                                      by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,46,56,55,54,53,58,81,83;
                                    (real_le:real->real->bool)
                                    ((real_mul:real->real->real)
                                     (k:real)
                                    ((real_mul:real->real->real)
                                     ((g:num->real) (n:num))
                                    ((real_inv:real->real)
                                    ((g:num->real) (n:num)))))
                                    ((real_mul:real->real->real)
                                     ((f:num->real) (n:num))
                                    ((real_inv:real->real)
                                    ((g:num->real) (n:num)))) [85]
                                      by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "g n * inv (g n) = &1")),4,46,56,55,54,53,58,81,82,84;
                                  qed
                                    by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,46,56,55,54,53,58,81,85;
                                  (real_lt:real->real->bool)
                                  ((real_of_num:num->real)0)
                                  ((real_inv:real->real)
                                  ((g:num->real) (n:num))) /\
                                  (real_le:real->real->bool)
                                  ((real_mul:real->real->real) (k:real)
                                  ((real_mul:real->real->real)
                                   ((g:num->real) (n:num))
                                  ((real_inv:real->real)
                                  ((g:num->real) (n:num)))))
                                  ((real_mul:real->real->real)
                                   ((f:num->real) (n:num))
                                  ((real_inv:real->real)
                                  ((g:num->real) (n:num)))) [86]
                                    by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < inv (g n)")),4,46,56,55,54,53,58,79,80;
                                  (real_lt:real->real->bool)
                                  ((real_of_num:num->real)0)
                                  ((real_inv:real->real)
                                  ((g:num->real) (n:num))) /\
                                  (real_le:real->real->bool)
                                  ((real_mul:real->real->real)
                                   ((real_mul:real->real->real)
                                    (k:real)
                                   ((g:num->real) (n:num)))
                                  ((real_inv:real->real)
                                  ((g:num->real) (n:num))))
                                  ((real_mul:real->real->real)
                                   ((f:num->real) (n:num))
                                  ((real_inv:real->real)
                                  ((g:num->real) (n:num)))) [87]
                                    by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_MUL_ASSOC]),4,46,56,55,54,53,58,86;
                                  ?(z:real).
                                      (real_lt:real->real->bool)
                                      ((real_of_num:num->real)0)
                                      (z:real) /\
                                      (real_le:real->real->bool)
                                      ((real_mul:real->real->real)
                                       ((real_mul:real->real->real)
                                        (k:real)
                                       ((g:num->real) (n:num)))
                                      (z:real))
                                      ((real_mul:real->real->real)
                                       ((f:num->real) (n:num))
                                      (z:real)) [88]
                                    by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "inv (g n)")),4,46,56,55,54,53,58,87;
                                  (real_le:real->real->bool)
                                  ((real_mul:real->real->real) (k:real)
                                  ((g:num->real) (n:num)))
                                  ((f:num->real) (n:num)) [89]
                                    by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_RCANCEL_IMP),4,46,56,55,54,53,58,88;
                                  (real_le:real->real->bool) (d:real)
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)2)
                                  (d:real)) /\
                                  (real_lt:real->real->bool)
                                  ((real_mul:real->real->real)
                                   ((real_of_num:num->real)2)
                                  (d:real))
                                  ((real_mul:real->real->real) (k:real)
                                  ((g:num->real) (n:num))) /\
                                  (real_le:real->real->bool)
                                  ((real_mul:real->real->real) (k:real)
                                  ((g:num->real) (n:num)))
                                  ((f:num->real) (n:num)) [90]
                                    by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""] 3 (REPEAT STRIP_TAC),4,46,56,55,54,53,58,60,72,89;
                                qed by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (prove
     ((parse_term
         "d <= &2 * d /\\ &2 * d < k * (g n) /\\ k * (g n) <= f n ==> d < f n"),
       (MESON_TAC (!REAL_REWRITES))))),4,46,56,55,54,53,58,90;
                                ~(real_le:real->real->bool) (k:real)
                                 ((real_mul:real->real->real)
                                  ((f:num->real) (n:num))
                                 ((real_inv:real->real)
                                 ((g:num->real) (n:num))))
                                ==> (real_lt:real->real->bool) (d:real)
                                    ((f:num->real) (n:num)) [91]
                                proof
                                  assume ~(real_le:real->real->bool)
                                          (k:real)
                                          ((real_mul:real->real->real)
                                           ((f:num->real) (n:num))
                                          ((real_inv:real->real)
                                          ((g:num->real) (n:num)))) [92];
                                  (real_lt:real->real->bool)
                                  ((real_mul:real->real->real)
                                   ((f:num->real) (n:num))
                                  ((real_inv:real->real)
                                  ((g:num->real) (n:num))))
                                  (k:real)
                                  ==> (real_lt:real->real->bool)
                                      (d:real)
                                      ((f:num->real) (n:num)) [93]
                                  proof
                                    assume (real_lt:real->real->bool)
                                           ((real_mul:real->real->real)
                                            ((f:num->real) (n:num))
                                           ((real_inv:real->real)
                                           ((g:num->real) (n:num))))
                                           (k:real) [94];
                                    (real_lt:real->real->bool)
                                    ((real_mul:real->real->real)
                                     ((f:num->real) (n:num))
                                    ((real_inv:real->real)
                                    ((g:num->real) (n:num))))
                                    (k:real)
                                    ==> (real_lt:real->real->bool)
                                        ((real_sub:real->real->real)
                                         ((real_mul:real->real->real)
                                          ((f:num->real) (n:num))
                                         ((real_inv:real->real)
                                         ((g:num->real) (n:num))))
                                        (k:real))
                                        ((real_of_num:num->real)0) [95]
                                      by MIZ3_HOL_CONTEXT ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""] (REAL_ARITH_TAC),4,46,56,55,54,53;
                                    (real_lt:real->real->bool)
                                    ((real_sub:real->real->real)
                                     ((real_mul:real->real->real)
                                      ((f:num->real) (n:num))
                                     ((real_inv:real->real)
                                     ((g:num->real) (n:num))))
                                    (k:real))
                                    ((real_of_num:num->real)0) [96]
                                      by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),4,46,56,55,54,53,94,95;
                                    (real_lt:real->real->bool)
                                    ((real_sub:real->real->real)
                                     ((real_mul:real->real->real)
                                      ((f:num->real) (n:num))
                                     ((real_inv:real->real)
                                     ((g:num->real) (n:num))))
                                    (k:real))
                                    ((real_of_num:num->real)0)
                                    ==> (real_lt:real->real->bool)
                                        (d:real)
                                        ((f:num->real) (n:num)) [97]
                                    proof
                                      assume (real_lt:real->real->bool)
                                             ((real_sub:real->real->real)
                                              ((real_mul:real->real->real)
                                               ((f:num->real) (n:num))
                                              ((real_inv:real->real)
                                              ((g:num->real) (n:num))))
                                             (k:real))
                                             ((real_of_num:num->real)0) [98];
                                      (real_lt:real->real->bool)
                                      ((real_sub:real->real->real)
                                       ((real_mul:real->real->real)
                                        ((f:num->real) (n:num))
                                       ((real_inv:real->real)
                                       ((g:num->real) (n:num))))
                                      (k:real))
                                      ((real_of_num:num->real)0)
                                      ==> (real_abs:real->real)
                                          ((real_sub:real->real->real)
                                           ((real_mul:real->real->real)
                                            ((f:num->real) (n:num))
                                           ((real_inv:real->real)
                                           ((g:num->real) (n:num))))
                                          (k:real)) =
                                          (real_sub:real->real->real)
                                          (k:real)
                                          ((real_mul:real->real->real)
                                           ((f:num->real) (n:num))
                                          ((real_inv:real->real)
                                          ((g:num->real) (n:num)))) [99]
                                        by MIZ3_HOL_CONTEXT ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""] (REAL_ARITH_TAC),4,46,56,55,54,53,94;
                                      (real_abs:real->real)
                                      ((real_sub:real->real->real)
                                       ((real_mul:real->real->real)
                                        ((f:num->real) (n:num))
                                       ((real_inv:real->real)
                                       ((g:num->real) (n:num))))
                                      (k:real)) =
                                      (real_sub:real->real->real)
                                      (k:real)
                                      ((real_mul:real->real->real)
                                       ((f:num->real) (n:num))
                                      ((real_inv:real->real)
                                      ((g:num->real) (n:num)))) [100]
                                        by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),4,46,56,55,54,53,94,98,99;
                                      (real_lt:real->real->bool)
                                      ((real_sub:real->real->real)
                                       ((real_mul:real->real->real)
                                        ((f:num->real) (n:num))
                                       ((real_inv:real->real)
                                       ((g:num->real) (n:num))))
                                      (k:real))
                                      ((real_of_num:num->real)0)
                                      ==> (real_lt:real->real->bool)
                                          ((real_mul:real->real->real)
                                           ((f:num->real) (n:num))
                                          ((real_inv:real->real)
                                          ((g:num->real) (n:num))))
                                          (k:real)
                                      ==> (real_lt:real->real->bool)
                                          ((real_sub:real->real->real)
                                           (k:real)
                                          ((real_mul:real->real->real)
                                           ((f:num->real) (n:num))
                                          ((real_inv:real->real)
                                          ((g:num->real) (n:num)))))
                                          ((real_mul:real->real->real)
                                           (k:real)
                                          ((real_inv:real->real)
                                          ((real_of_num:num->real)2)))
                                      ==> (real_lt:real->real->bool)
                                          (d:real)
                                          ((f:num->real) (n:num)) [101]
                                      proof
                                        assume (real_lt:real->real->bool)
                                               ((real_sub:real->real->real)
                                                ((real_mul:real->real->real)
                                                 ((f:num->real)
                                                 (n:num))
                                                ((real_inv:real->real)
                                                ((g:num->real) (n:num))))
                                               (k:real))
                                               ((real_of_num:num->real)0) [102];
                                        assume (real_lt:real->real->bool)
                                               ((real_mul:real->real->real)
                                                ((f:num->real) (n:num))
                                               ((real_inv:real->real)
                                               ((g:num->real) (n:num))))
                                               (k:real) [103];
                                        assume (real_lt:real->real->bool)
                                               ((real_sub:real->real->real)
                                                (k:real)
                                               ((real_mul:real->real->real)
                                                ((f:num->real) (n:num))
                                               ((real_inv:real->real)
                                               ((g:num->real) (n:num)))))
                                               ((real_mul:real->real->real)
                                                (k:real)
                                               ((real_inv:real->real)
                                               ((real_of_num:num->real)2))) [104];
                                        (real_lt:real->real->bool)
                                        ((real_sub:real->real->real)
                                         (k:real)
                                        ((real_mul:real->real->real)
                                         ((f:num->real) (n:num))
                                        ((real_inv:real->real)
                                        ((g:num->real) (n:num)))))
                                        ((real_mul:real->real->real)
                                         (k:real)
                                        ((real_inv:real->real)
                                        ((real_of_num:num->real)2)))
                                        ==> (real_lt:real->real->bool)
                                            ((real_mul:real->real->real)
                                             (k:real)
                                            ((real_inv:real->real)
                                            ((real_of_num:num->real)2)))
                                            ((real_mul:real->real->real)
                                             ((f:num->real) (n:num))
                                            ((real_inv:real->real)
                                            ((g:num->real) (n:num)))) [105]
                                          by MIZ3_HOL_CONTEXT ["Z-4"; "Z-1"; "Z-0"; "Z-7"; "Z-6"; "Z-5"; "Z-3"; "Z-2"] (REAL_ARITH_TAC),4,46,56,55,54,104,103,102;
                                        (real_lt:real->real->bool)
                                        ((real_mul:real->real->real)
                                         (k:real)
                                        ((real_inv:real->real)
                                        ((real_of_num:num->real)2)))
                                        ((real_mul:real->real->real)
                                         ((f:num->real) (n:num))
                                        ((real_inv:real->real)
                                        ((g:num->real) (n:num)))) [106]
                                          by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; "Z-7"; "Z-6"; "Z-5"; "Z-3"; "Z-2"] 1 (USE_THEN "Z-5" MP_TAC),4,46,56,55,54,104,103,102,105;
                                        (real_lt:real->real->bool)
                                        ((real_mul:real->real->real)
                                         (k:real)
                                        ((real_inv:real->real)
                                        ((real_of_num:num->real)2)))
                                        ((real_mul:real->real->real)
                                         ((f:num->real) (n:num))
                                        ((real_inv:real->real)
                                        ((g:num->real) (n:num))))
                                        ==> (real_lt:real->real->bool)
                                            (d:real)
                                            ((f:num->real) (n:num)) [107]
                                        proof
                                          assume (real_lt:real->real->bool)
                                                 ((real_mul:real->real->real)
                                                  (k:real)
                                                 ((real_inv:real->real)
                                                 ((real_of_num:num->real)2)))
                                                 ((real_mul:real->real->real)
                                                  ((f:num->real)
                                                  (n:num))
                                                 ((real_inv:real->real)
                                                 ((g:num->real)
                                                 (n:num)))) [108];
                                          (real_le:real->real->bool)
                                          ((real_of_num:num->real)0)
                                          ((real_mul:real->real->real)
                                           ((real_of_num:num->real)2)
                                          ((real_mul:real->real->real)
                                           (d:real)
                                          ((real_inv:real->real)
                                          (k:real)))) /\
                                          (real_lt:real->real->bool)
                                          ((real_mul:real->real->real)
                                           ((real_of_num:num->real)2)
                                          ((real_mul:real->real->real)
                                           (d:real)
                                          ((real_inv:real->real)
                                          (k:real))))
                                          ((g:num->real) (n:num)) [109]
                                            by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-3"; "Z-2"] 2 (CONJ_TAC),4,46,56,55,54,104,103,102,108,56,54;
                                          ?(y:real).
                                              (real_le:real->real->bool)
                                              ((real_of_num:num->real)0)
                                              (y:real) /\
                                              (real_lt:real->real->bool)
                                              (y:real)
                                              ((g:num->real) (n:num)) [110]
                                            by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-3"; "Z-2"] 1 (EXISTS_TAC (parse_term "&2 * d * inv k")),4,46,56,55,54,104,103,102,108,109;
                                          (real_lt:real->real->bool)
                                          ((real_of_num:num->real)0)
                                          ((g:num->real) (n:num)) [111]
                                            by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-3"; "Z-2"] 1 (MATCH_MP_TAC REAL_LET_TRANS),4,46,56,55,54,104,103,102,108,110;
                                          (real_lt:real->real->bool)
                                          ((real_of_num:num->real)0)
                                          ((g:num->real) (n:num))
                                          ==> (real_lt:real->real->bool)
                                              ((real_mul:real->real->real)
                                               (k:real)
                                              ((g:num->real) (n:num)))
                                              ((real_mul:real->real->real)
                                               ((real_of_num:num->real)2)
                                              ((f:num->real) (n:num))) [112]
                                          proof
                                            assume (real_lt:real->real->bool)
                                                   ((real_of_num:num->real)0)
                                                   ((g:num->real)
                                                   (n:num)) [113];
                                            (real_lt:real->real->bool)
                                            ((real_of_num:num->real)0)
                                            ((real_inv:real->real)
                                            ((real_of_num:num->real)2)) [114]
                                              by MIZ3_HOL_CONTEXT ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,46,56,55,54,104,103,102,108,113;
                                            (real_lt:real->real->bool)
                                            ((real_of_num:num->real)0)
                                            ((real_inv:real->real)
                                            ((g:num->real) (n:num))) [115]
                                              by MIZ3_HOL_CONTEXT ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_LT_INV]),4,46,56,55,54,104,103,102,108,113;
                                            (real_lt:real->real->bool)
                                            ((real_of_num:num->real)0)
                                            ((g:num->real) (n:num))
                                            ==> (real_mul:real->real->real)
                                                ((g:num->real) (n:num))
                                                ((real_inv:real->real)
                                                ((g:num->real) (n:num))) =
                                                (real_of_num:num->real)1 [116]
                                              by MIZ3_HOL_CONTEXT ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_MUL_RINV; REAL_LT_IMP_NZ]),4,46,56,55,54,104,103,102,108;
                                            (real_mul:real->real->real)
                                            ((g:num->real) (n:num))
                                            ((real_inv:real->real)
                                            ((g:num->real) (n:num))) =
                                            (real_of_num:num->real)1 [117]
                                              by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),4,46,56,55,54,104,103,102,108,113,116;
                                            (real_lt:real->real->bool)
                                            ((real_mul:real->real->real)
                                             (k:real)
                                            ((real_mul:real->real->real)
                                             ((real_inv:real->real)
                                             ((real_of_num:num->real)2))
                                            ((real_of_num:num->real)1)))
                                            ((real_mul:real->real->real)
                                             ((real_inv:real->real)
                                             ((g:num->real) (n:num)))
                                            ((f:num->real) (n:num))) [118]
                                              by MIZ3_HOL_CONTEXT ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_MUL_RID; REAL_MUL_SYM]),4,46,56,55,54,104,103,102,108,113;
                                            (real_mul:real->real->real)
                                            ((g:num->real) (n:num))
                                            ((real_inv:real->real)
                                            ((g:num->real) (n:num))) =
                                            (real_of_num:num->real)1
                                            ==> (real_lt:real->real->bool)
                                                ((real_mul:real->real->real)
                                                 (k:real)
                                                ((real_mul:real->real->real)
                                                 ((real_inv:real->real)
                                                 ((real_of_num:num->real)2))
                                                ((real_mul:real->real->real)
                                                 ((g:num->real)
                                                 (n:num))
                                                ((real_inv:real->real)
                                                ((g:num->real) (n:num))))))
                                                ((real_mul:real->real->real)
                                                 ((real_inv:real->real)
                                                 ((g:num->real)
                                                 (n:num)))
                                                ((f:num->real) (n:num))) [119]
                                              by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,46,56,55,54,104,103,102,108,113,118;
                                            (real_lt:real->real->bool)
                                            ((real_mul:real->real->real)
                                             (k:real)
                                            ((real_mul:real->real->real)
                                             ((real_inv:real->real)
                                             ((real_of_num:num->real)2))
                                            ((real_mul:real->real->real)
                                             ((g:num->real) (n:num))
                                            ((real_inv:real->real)
                                            ((g:num->real) (n:num))))))
                                            ((real_mul:real->real->real)
                                             ((real_inv:real->real)
                                             ((g:num->real) (n:num)))
                                            ((f:num->real) (n:num))) [120]
                                              by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "g n * inv (g n) = &1")),4,46,56,55,54,104,103,102,108,113,117,119;
                                            (real_lt:real->real->bool)
                                            ((real_mul:real->real->real)
                                             ((real_inv:real->real)
                                             ((g:num->real) (n:num)))
                                            ((real_mul:real->real->real)
                                             ((real_mul:real->real->real)
                                              ((real_inv:real->real)
                                              ((real_of_num:num->real)2))
                                             (k:real))
                                            ((g:num->real) (n:num))))
                                            ((real_mul:real->real->real)
                                             ((real_inv:real->real)
                                             ((g:num->real) (n:num)))
                                            ((f:num->real) (n:num))) [121]
                                              by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [ARITH_RULE (parse_term "a * (b * c) * d = c * b * (d * a)")]),4,46,56,55,54,104,103,102,108,113,120;
                                            (real_lt:real->real->bool)
                                            ((real_of_num:num->real)0)
                                            ((real_inv:real->real)
                                            ((g:num->real) (n:num))) /\
                                            (real_lt:real->real->bool)
                                            ((real_mul:real->real->real)
                                             ((real_inv:real->real)
                                             ((g:num->real) (n:num)))
                                            ((real_mul:real->real->real)
                                             ((real_mul:real->real->real)
                                              ((real_inv:real->real)
                                              ((real_of_num:num->real)2))
                                             (k:real))
                                            ((g:num->real) (n:num))))
                                            ((real_mul:real->real->real)
                                             ((real_inv:real->real)
                                             ((g:num->real) (n:num)))
                                            ((f:num->real) (n:num))) [122]
                                              by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,46,56,55,54,104,103,102,108,113,115,121;
                                            ?(x:real).
                                                (real_lt:real->real->bool)
                                                ((real_of_num:num->real)0)
                                                (x:real) /\
                                                (real_lt:real->real->bool)
                                                ((real_mul:real->real->real)
                                                 (x:real)
                                                ((real_mul:real->real->real)
                                                 ((real_mul:real->real->real)
                                                  ((real_inv:real->real)
                                                  ((real_of_num:num->real)2))
                                                 (k:real))
                                                ((g:num->real) (n:num))))
                                                ((real_mul:real->real->real)
                                                 (x:real)
                                                ((f:num->real) (n:num))) [123]
                                              by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "inv(g n)")),4,46,56,55,54,104,103,102,108,113,122;
                                            (real_lt:real->real->bool)
                                            ((real_mul:real->real->real)
                                             ((real_mul:real->real->real)
                                              ((real_inv:real->real)
                                              ((real_of_num:num->real)2))
                                             (k:real))
                                            ((g:num->real) (n:num)))
                                            ((f:num->real) (n:num)) [124]
                                              by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_LCANCEL_IMP),4,46,56,55,54,104,103,102,108,113,123;
                                            (real_lt:real->real->bool)
                                            ((real_mul:real->real->real)
                                             ((real_inv:real->real)
                                             ((real_of_num:num->real)2))
                                            ((real_mul:real->real->real)
                                             (k:real)
                                            ((g:num->real) (n:num))))
                                            ((real_mul:real->real->real)
                                             ((real_inv:real->real)
                                             ((real_of_num:num->real)2))
                                            ((real_mul:real->real->real)
                                             ((real_of_num:num->real)2)
                                            ((f:num->real) (n:num)))) [125]
                                              by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [ARITH_RULE (parse_term "inv(&2) * &2 = &1"); REAL_MUL_LID; REAL_MUL_ASSOC]),4,46,56,55,54,104,103,102,108,113,124;
                                            (real_lt:real->real->bool)
                                            ((real_of_num:num->real)0)
                                            ((real_inv:real->real)
                                            ((real_of_num:num->real)2)) /\
                                            (real_lt:real->real->bool)
                                            ((real_mul:real->real->real)
                                             ((real_inv:real->real)
                                             ((real_of_num:num->real)2))
                                            ((real_mul:real->real->real)
                                             (k:real)
                                            ((g:num->real) (n:num))))
                                            ((real_mul:real->real->real)
                                             ((real_inv:real->real)
                                             ((real_of_num:num->real)2))
                                            ((real_mul:real->real->real)
                                             ((real_of_num:num->real)2)
                                            ((f:num->real) (n:num)))) [126]
                                              by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,46,56,55,54,104,103,102,108,113,114,125;
                                            ?(x:real).
                                                (real_lt:real->real->bool)
                                                ((real_of_num:num->real)0)
                                                (x:real) /\
                                                (real_lt:real->real->bool)
                                                ((real_mul:real->real->real)
                                                 (x:real)
                                                ((real_mul:real->real->real)
                                                 (k:real)
                                                ((g:num->real) (n:num))))
                                                ((real_mul:real->real->real)
                                                 (x:real)
                                                ((real_mul:real->real->real)
                                                 ((real_of_num:num->real)2)
                                                ((f:num->real) (n:num)))) [127]
                                              by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "inv(&2)")),4,46,56,55,54,104,103,102,108,113,126;
                                          qed
                                            by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_LCANCEL_IMP),4,46,56,55,54,104,103,102,108,113,127;
                                          (real_lt:real->real->bool)
                                          ((real_mul:real->real->real)
                                           (k:real)
                                          ((g:num->real) (n:num)))
                                          ((real_mul:real->real->real)
                                           ((real_of_num:num->real)2)
                                          ((f:num->real) (n:num))) [128]
                                            by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < g n")),4,46,56,55,54,104,103,102,108,111,112;
                                          (real_lt:real->real->bool)
                                          ((real_mul:real->real->real)
                                           (k:real)
                                          ((g:num->real) (n:num)))
                                          ((real_mul:real->real->real)
                                           ((real_of_num:num->real)2)
                                          ((f:num->real) (n:num)))
                                          ==> (real_lt:real->real->bool)
                                              (d:real)
                                              ((f:num->real) (n:num)) [129]
                                          proof
                                            assume (real_lt:real->real->bool)
                                                   ((real_mul:real->real->real)
                                                    (k:real)
                                                   ((g:num->real)
                                                   (n:num)))
                                                   ((real_mul:real->real->real)
                                                    ((real_of_num:num->real)2)
                                                   ((f:num->real)
                                                   (n:num))) [130];
                                            (real_lt:real->real->bool)
                                            ((real_of_num:num->real)0)
                                            ((real_inv:real->real)
                                            (k:real)) [131]
                                              by MIZ3_HOL_CONTEXT ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_LT_INV]),4,46,56,55,54,104,103,102,108,130;
                                            (real_lt:real->real->bool)
                                            ((real_mul:real->real->real)
                                             ((real_mul:real->real->real)
                                              ((real_of_num:num->real)2)
                                             (d:real))
                                            ((real_inv:real->real)
                                            (k:real)))
                                            ((g:num->real) (n:num)) [132]
                                              by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_MUL_ASSOC]),4,46,56,55,54,104,103,102,108,130,54;
                                            (real_mul:real->real->real)
                                            (k:real)
                                            ((real_inv:real->real)
                                            (k:real)) =
                                            (real_of_num:num->real)1 [133]
                                              by MIZ3_HOL_CONTEXT ["Z-4"; "Z-1"; "Z-0"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-3"; "Z-2"] (ASM_MESON_TAC [REAL_MUL_RINV; REAL_LT_IMP_NZ]),4,46,56,55,54,104,103,102,108,130;
                                            (real_le:real->real->bool)
                                            ((g:num->real) (n:num))
                                            ((real_mul:real->real->real)
                                             ((g:num->real) (n:num))
                                            ((real_of_num:num->real)1)) [134]
                                              by MIZ3_HOL_CONTEXT ["Z-4"; "Z-1"; "Z-0"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-3"; "Z-2"] (REAL_ARITH_TAC),4,46,56,55,54,104,103,102,108,130;
                                            (real_mul:real->real->real)
                                            (k:real)
                                            ((real_inv:real->real)
                                            (k:real)) =
                                            (real_of_num:num->real)1
                                            ==> (real_le:real->real->bool)
                                                ((g:num->real) (n:num))
                                                ((real_mul:real->real->real)
                                                 ((g:num->real)
                                                 (n:num))
                                                ((real_mul:real->real->real)
                                                 (k:real)
                                                ((real_inv:real->real)
                                                (k:real)))) [135]
                                              by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-3"; "Z-2"] 1 (DISCH_THEN SUBST1_TAC),4,46,56,55,54,104,103,102,108,130,134;
                                            (real_le:real->real->bool)
                                            ((g:num->real) (n:num))
                                            ((real_mul:real->real->real)
                                             ((g:num->real) (n:num))
                                            ((real_mul:real->real->real)
                                             (k:real)
                                            ((real_inv:real->real)
                                            (k:real)))) [136]
                                              by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-3"; "Z-2"] 2 (CLAIM (parse_term "k * inv k = &1")),4,46,56,55,54,104,103,102,108,130,133,135;
                                            (real_le:real->real->bool)
                                            ((g:num->real) (n:num))
                                            ((real_mul:real->real->real)
                                             ((real_mul:real->real->real)
                                              (k:real)
                                             ((g:num->real) (n:num)))
                                            ((real_inv:real->real)
                                            (k:real))) [137]
                                              by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-3"; "Z-2"] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "(a * b) * c = b * (a * c)")]),4,46,56,55,54,104,103,102,108,130,136;
                                            (real_lt:real->real->bool)
                                            ((real_mul:real->real->real)
                                             ((real_mul:real->real->real)
                                              ((real_of_num:num->real)2)
                                             (d:real))
                                            ((real_inv:real->real)
                                            (k:real)))
                                            ((g:num->real) (n:num)) /\
                                            (real_le:real->real->bool)
                                            ((g:num->real) (n:num))
                                            ((real_mul:real->real->real)
                                             ((real_mul:real->real->real)
                                              (k:real)
                                             ((g:num->real) (n:num)))
                                            ((real_inv:real->real)
                                            (k:real))) [138]
                                              by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),4,46,56,55,54,104,103,102,108,130,132,137;
                                            ?(y:real).
                                                (real_lt:real->real->bool)
                                                ((real_mul:real->real->real)
                                                 ((real_mul:real->real->real)
                                                  ((real_of_num:num->real)2)
                                                 (d:real))
                                                ((real_inv:real->real)
                                                (k:real)))
                                                (y:real) /\
                                                (real_le:real->real->bool)
                                                (y:real)
                                                ((real_mul:real->real->real)
                                                 ((real_mul:real->real->real)
                                                  (k:real)
                                                 ((g:num->real)
                                                 (n:num)))
                                                ((real_inv:real->real)
                                                (k:real))) [139]
                                              by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "g n")),4,46,56,55,54,104,103,102,108,130,138;
                                            (real_lt:real->real->bool)
                                            ((real_mul:real->real->real)
                                             ((real_mul:real->real->real)
                                              ((real_of_num:num->real)2)
                                             (d:real))
                                            ((real_inv:real->real)
                                            (k:real)))
                                            ((real_mul:real->real->real)
                                             ((real_mul:real->real->real)
                                              (k:real)
                                             ((g:num->real) (n:num)))
                                            ((real_inv:real->real)
                                            (k:real))) [140]
                                              by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LTE_TRANS),4,46,56,55,54,104,103,102,108,130,139;
                                            (real_lt:real->real->bool)
                                            ((real_of_num:num->real)0)
                                            ((real_inv:real->real)
                                            (k:real)) /\
                                            (real_lt:real->real->bool)
                                            ((real_mul:real->real->real)
                                             ((real_mul:real->real->real)
                                              ((real_of_num:num->real)2)
                                             (d:real))
                                            ((real_inv:real->real)
                                            (k:real)))
                                            ((real_mul:real->real->real)
                                             ((real_mul:real->real->real)
                                              (k:real)
                                             ((g:num->real) (n:num)))
                                            ((real_inv:real->real)
                                            (k:real))) [141]
                                              by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),4,46,56,55,54,104,103,102,108,130,131,140;
                                            ?(z:real).
                                                (real_lt:real->real->bool)
                                                ((real_of_num:num->real)0)
                                                (z:real) /\
                                                (real_lt:real->real->bool)
                                                ((real_mul:real->real->real)
                                                 ((real_mul:real->real->real)
                                                  ((real_of_num:num->real)2)
                                                 (d:real))
                                                (z:real))
                                                ((real_mul:real->real->real)
                                                 ((real_mul:real->real->real)
                                                  (k:real)
                                                 ((g:num->real)
                                                 (n:num)))
                                                (z:real)) [142]
                                              by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "inv k")),4,46,56,55,54,104,103,102,108,130,141;
                                            (real_lt:real->real->bool)
                                            ((real_mul:real->real->real)
                                             ((real_of_num:num->real)2)
                                            (d:real))
                                            ((real_mul:real->real->real)
                                             (k:real)
                                            ((g:num->real) (n:num))) [143]
                                              by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_RCANCEL_IMP),4,46,56,55,54,104,103,102,108,130,142;
                                            (real_lt:real->real->bool)
                                            ((real_mul:real->real->real)
                                             ((real_of_num:num->real)2)
                                            (d:real))
                                            ((real_mul:real->real->real)
                                             (k:real)
                                            ((g:num->real) (n:num)))
                                            ==> (real_lt:real->real->bool)
                                                (d:real)
                                                ((f:num->real) (n:num)) [144]
                                            proof
                                              assume (real_lt:real->real->bool)
                                                     ((real_mul:real->real->real)
                                                      ((real_of_num:num->real)2)
                                                     (d:real))
                                                     ((real_mul:real->real->real)
                                                      (k:real)
                                                     ((g:num->real)
                                                     (n:num))) [145];
                                              (real_lt:real->real->bool)
                                              ((real_mul:real->real->real)
                                               (k:real)
                                              ((g:num->real) (n:num)))
                                              ((real_mul:real->real->real)
                                               ((real_of_num:num->real)2)
                                              ((f:num->real) (n:num)))
                                              ==> (real_lt:real->real->bool)
                                                  ((real_mul:real->real->real)
                                                   ((real_of_num:num->real)2)
                                                  (d:real))
                                                  ((real_mul:real->real->real)
                                                   (k:real)
                                                  ((g:num->real)
                                                  (n:num)))
                                              ==> (real_lt:real->real->bool)
                                                  ((real_mul:real->real->real)
                                                   ((real_of_num:num->real)2)
                                                  (d:real))
                                                  ((real_mul:real->real->real)
                                                   ((real_of_num:num->real)2)
                                                  ((f:num->real)
                                                  (n:num))) [146]
                                                by MIZ3_HOL_CONTEXT ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,46,56,55,54,104,103,102,108;
                                              (real_lt:real->real->bool)
                                              ((real_mul:real->real->real)
                                               ((real_of_num:num->real)2)
                                              (d:real))
                                              ((real_mul:real->real->real)
                                               (k:real)
                                              ((g:num->real) (n:num)))
                                              ==> (real_lt:real->real->bool)
                                                  ((real_mul:real->real->real)
                                                   ((real_of_num:num->real)2)
                                                  (d:real))
                                                  ((real_mul:real->real->real)
                                                   ((real_of_num:num->real)2)
                                                  ((f:num->real)
                                                  (n:num))) [147]
                                                by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),4,46,56,55,54,104,103,102,108,130,146;
                                              (real_lt:real->real->bool)
                                              ((real_mul:real->real->real)
                                               ((real_of_num:num->real)2)
                                              (d:real))
                                              ((real_mul:real->real->real)
                                               ((real_of_num:num->real)2)
                                              ((f:num->real) (n:num))) [148]
                                                by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),4,46,56,55,54,104,103,102,108,130,145,147;
                                              (real_lt:real->real->bool)
                                              ((real_mul:real->real->real)
                                               ((real_of_num:num->real)2)
                                              (d:real))
                                              ((real_mul:real->real->real)
                                               ((real_of_num:num->real)2)
                                              ((f:num->real) (n:num)))
                                              ==> (real_lt:real->real->bool)
                                                  (d:real)
                                                  ((f:num->real)
                                                  (n:num)) [149]
                                                by MIZ3_HOL_CONTEXT ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,46,56,55,54,104,103,102,108,130,145;
                                            qed
                                              by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&2 * d < &2 * f n")),4,46,56,55,54,104,103,102,108,130,145,148,149;
                                          qed
                                            by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&2 * d < k * g n")),4,46,56,55,54,104,103,102,108,130,143,144;
                                        qed
                                          by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "k * g n < &2 * f n")),4,46,56,55,54,104,103,102,108,128,129;
                                      qed
                                        by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "k * inv(&2) < f n * inv (g n)")),4,46,56,55,54,104,103,102,106,107;
                                      (real_abs:real->real)
                                      ((real_sub:real->real->real)
                                       ((real_mul:real->real->real)
                                        ((f:num->real) (n:num))
                                       ((real_inv:real->real)
                                       ((g:num->real) (n:num))))
                                      (k:real)) =
                                      (real_sub:real->real->real)
                                      (k:real)
                                      ((real_mul:real->real->real)
                                       ((f:num->real) (n:num))
                                      ((real_inv:real->real)
                                      ((g:num->real) (n:num))))
                                      ==> (real_lt:real->real->bool)
                                          (d:real)
                                          ((f:num->real) (n:num)) [150]
                                        by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) RULE_ASSUM_TAC REWRITE_RULE) list)),4,46,56,55,54,53,94,98,101;
                                    qed
                                      by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "abs (f n * inv (g n) - k) = k - (f n * inv (g n))")),4,46,56,55,54,53,94,98,100,150;
                                  qed
                                    by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""] 2 (CLAIM (parse_term "f n * inv (g n) - k < &0")),4,46,56,55,54,53,94,96,97;
                                qed
                                  by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [REAL_NOT_LE])),4,46,56,55,54,53,92,93;
                              qed
                                by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""] 2 (CASES_ON (parse_term "k <= f n * inv (g n)")),4,46,56,55,54,53,57,91;
                            qed
                              by MIZ3_HOL_BRANCHES ["Z-4"; "Z-1"; "Z-0"; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [real_div])),4,46,45,43,49,51,52;
                          qed
                            by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-1"; "Z-0"; ""; ""; ""] 1 (FIRST_X_ASSUM (fun x -> FIRST_X_ASSUM (fun y -> ASSUME_TAC (MATCH_MP y x)))),4,47,46,45,43,42,49,50;
                        qed
                          by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun x -> FIRST_X_ASSUM (fun y -> ASSUME_TAC (MATCH_MP y x)))),4,47,46,45,44,43,42,41,48;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [GE])),4,10,15,23,25,27,39,38,40;
                      (M:num) <= (n:num) /\ (K:num) <= (n:num)
                      ==> (real_lt:real->real->bool) (d:real)
                          ((f:num->real) (n:num)) [151]
                        by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-1"; "Z-0"; ""; ""] 1 (STRIP_TAC),4,10,15,23,25,27,37;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-1"; "Z-0"; ""; ""] 2 (CLAIM (parse_term "M <= n /\\ K <= (n:num)")),4,10,15,23,25,27,36,151;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-1"; "Z-0"; ""] 1 (EXISTS_TAC (parse_term "nmax M K")),4,10,15,23,25,26;
                  (?(N:num).
                       !(n:num).
                           (N:num) <= (n:num)
                           ==> (real_lt:real->real->bool)
                               ((real_mul:real->real->real)
                                ((real_of_num:num->real)2)
                               ((real_div:real->real->real) (d:real)
                               (k:real)))
                               ((g:num->real) (n:num)))
                  ==> (?(N:num).
                           !(n:num).
                               (N:num) <= (n:num)
                               ==> 
                               (real_lt:real->real->bool) (d:real)
                               ((f:num->real) (n:num))) [152]
                    by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-1"; "Z-0"] 1 (DISCH_THEN (X_CHOOSE_TAC (parse_term "K:num"))),4,10,15,23,24;
                  ?(N:num).
                      !(n:num).
                          (N:num) <= (n:num)
                          ==> (real_lt:real->real->bool) (d:real)
                              ((f:num->real) (n:num)) [153]
                    by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-1"; "Z-0"; "Z-2"] 1 (POP_ASSUM (fun x -> USE_THEN "Z-0" (fun y -> MP_TAC (MATCH_MP x y)))),4,10,15,23,12,152;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (LABEL_ALL_TAC),4,10,12,15,23,153;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CLAIM (parse_term "&0 <= &2 * d / k")),4,10,12,15,21,22;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),4,10,12,14;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "d:real")),4,10,12,13;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,10,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM (X_CHOOSE_TAC (parse_term "M:num"))),4,8,9;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_div:real->real->real) (k:real) ((real_of_num:num->real)2))
      ==> (!(e:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (e:real)
               ==> (?(N:num).
                    !(n:num).
                    (n:num) >= (N:num)
                    ==> 
                    (real_lt:real->real->bool)
                    (
                    (real_abs:real->real)
                    (
                    (real_sub:real->real->real)
                    (
                    (real_div:real->real->real)
                    ((f:num->real) (n:num))
                    ((g:num->real) (n:num)))
                    (k:real)))
                    (e:real)))
      ==> (!(c:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (c:real)
               ==> (?(N:num).
                    !(n:num).
                    (N:num) <= (n:num)
                    ==> 
                    (real_lt:real->real->bool) (c:real)
                    ((g:num->real) (n:num))))
      ==> (!(c:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (c:real)
               ==> (?(N:num).
                    !(n:num).
                    (N:num) <= (n:num)
                    ==> 
                    (real_lt:real->real->bool) (c:real)
                    ((f:num->real) (n:num)))) [154]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (fun x ->
     DISCH_THEN
       (fun y -> ASSUME_TAC (MATCH_MP (ISPEC (parse_term "k / &2") y) x)))),4,7;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (CLAIM (parse_term "&0 < k / &2")),4,6,154;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  !(k:real) (f:num->real) 
      (g:num->real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (k:real)
      ==> (!(e:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (e:real)
               ==> 
               (?(N:num).
                !(n:num).
                (n:num) >= (N:num)
                ==> 
                (real_lt:real->real->bool)
                (
                (real_abs:real->real)
                (
                (real_sub:real->real->real)
                (
                (real_div:real->real->real) ((f:num->real) (n:num))
                ((g:num->real) (n:num)))
                (k:real)))
                (e:real)))
      ==> (!(c:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (c:real)
               ==> 
               (?(N:num).
                !(n:num).
                (N:num) <= (n:num)
                ==> 
                (real_lt:real->real->bool) (c:real)
                ((g:num->real) (n:num))))
      ==> (!(c:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (c:real)
               ==> 
               (?(N:num).
                !(n:num).
                (N:num) <= (n:num)
                ==> 
                (real_lt:real->real->bool) (c:real)
                ((f:num->real) (n:num)))) [155]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SEQ; mono_unbounded_above_pos; AND_IMP_THM]),155;
|miz}))]);;
(* }}} *)

let mua_neg = prove_by_refinement(
 `!f. mono_unbounded_above f = mono_unbounded_below (\n. -- (f n))`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:474:4:mua_neg:0", {miz|forall f. mono_unbounded_above f <=> mono_unbounded_below (\n. --f n) by MESON_TAC
  [mono_unbounded_above;
  mono_unbounded_below;
  REAL_ARITH (parse_term "x < y ==> --y < -- x");
  REAL_ARITH (parse_term "-- (-- x) = x")];
|miz}))]);;

(* }}} *)

let mua_neg2 = prove_by_refinement(
 `!f. mono_unbounded_below f = mono_unbounded_above (\n. -- (f n))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:484:4:mua_neg2:0", {miz|forall f. mono_unbounded_below f <=> mono_unbounded_above (\n. --f n) by MESON_TAC
  [mono_unbounded_above;
  mono_unbounded_below;
  REAL_ARITH (parse_term "x < y ==> --y < -- x");
  REAL_ARITH (parse_term "-- (-- x) = x")];
|miz}))]);;
(* }}} *)

let mua_quotient_limit_neg = prove_by_refinement(
 `!k f g. &0 < k /\ (\n. f n / g n) --> k /\ mono_unbounded_below g
    ==> mono_unbounded_below f`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:492:4:mua_quotient_limit_neg:0", {miz|!(k:real) (f:num->real) (g:num->real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (k:real) /\
    (\(n:num).
         (real_div:real->real->real) ((f:num->real) (n:num))
         ((g:num->real) (n:num))) tends_num_real
    (k:real) /\
    (mono_unbounded_below:(num->real)->bool) (g:num->real)
    ==> (mono_unbounded_below:(num->real)->bool) (f:num->real) [1]
proof
  !(g:num->real) (f:num->real) (k:real).
      (mono_unbounded_above:(num->real)->bool)
      (\(n:num). (real_neg:real->real) ((g:num->real) (n:num)))
      ==> (\(n:num).
               (real_div:real->real->real) ((f:num->real) (n:num))
               ((g:num->real) (n:num))) tends_num_real
          (k:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (k:real)
      ==> (mono_unbounded_above:(num->real)->bool)
          (\(n:num). (real_neg:real->real) ((f:num->real) (n:num))) [2]
  proof
    let g f be num->real;
    let k be real;
    assume (mono_unbounded_above:(num->real)->bool)
           (\(n:num). (real_neg:real->real) ((g:num->real) (n:num))) [3];
    assume (\(n:num).
                (real_div:real->real->real) ((f:num->real) (n:num))
                ((g:num->real) (n:num))) tends_num_real
           (k:real) [4];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (k:real) [5];
    !(e:real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
        ==> (!(e:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (e:real)
                 ==> (?(N:num).
                          !(n:num).
                              (n:num) >= (N:num)
                              ==> (real_lt:real->real->bool)
                                  ((real_abs:real->real)
                                  ((real_sub:real->real->real)
                                   ((real_div:real->real->real)
                                    ((f:num->real) (n:num))
                                   ((g:num->real) (n:num)))
                                  (k:real)))
                                  (e:real)))
        ==> (?(N:num).
                 !(n:num).
                     (n:num) >= (N:num)
                     ==> (real_lt:real->real->bool)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real)
                          ((real_div:real->real->real)
                           ((real_neg:real->real)
                           ((f:num->real) (n:num)))
                          ((real_neg:real->real)
                          ((g:num->real) (n:num))))
                         (k:real)))
                         (e:real)) [6]
    proof
      let e be real;
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real) [7];
      !(N:num).
          (!(n:num).
               (n:num) >= (N:num)
               ==> (real_lt:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real)
                    ((real_div:real->real->real)
                     ((f:num->real) (n:num))
                    ((g:num->real) (n:num)))
                   (k:real)))
                   (e:real))
          ==> (?(N:num).
                   !(n:num).
                       (n:num) >= (N:num)
                       ==> (real_lt:real->real->bool)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real)
                            ((real_div:real->real->real)
                             ((real_neg:real->real)
                             ((f:num->real) (n:num)))
                            ((real_neg:real->real)
                            ((g:num->real) (n:num))))
                           (k:real)))
                           (e:real)) [8]
      proof
        let N be num;
        assume !(n:num).
                   (n:num) >= (N:num)
                   ==> (real_lt:real->real->bool)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real)
                        ((real_div:real->real->real)
                         ((f:num->real) (n:num))
                        ((g:num->real) (n:num)))
                       (k:real)))
                       (e:real) [9];
        !(n:num).
            (n:num) >= (N:num)
            ==> (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((real_div:real->real->real)
                  ((real_neg:real->real) ((f:num->real) (n:num)))
                 ((real_neg:real->real) ((g:num->real) (n:num))))
                (k:real)))
                (e:real) [10]
        proof
          let n be num;
          assume (n:num) >= (N:num) [11];
          (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_mul:real->real->real) ((f:num->real) (n:num))
           ((real_inv:real->real) ((g:num->real) (n:num))))
          (k:real)))
          (e:real) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [real_div]),5,7,9,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_NEG_MUL2; REAL_INV_NEG]),5,7,9,11,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "N")),5,7,9,10;
      (?(N:num).
           !(n:num).
               (n:num) >= (N:num)
               ==> (real_lt:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real)
                    ((real_div:real->real->real)
                     ((f:num->real) (n:num))
                    ((g:num->real) (n:num)))
                   (k:real)))
                   (e:real))
      ==> (?(N:num).
               !(n:num).
                   (n:num) >= (N:num)
                   ==> (real_lt:real->real->bool)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real)
                        ((real_div:real->real->real)
                         ((real_neg:real->real)
                         ((f:num->real) (n:num)))
                        ((real_neg:real->real) ((g:num->real) (n:num))))
                       (k:real)))
                       (e:real)) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),5,7,8;
      ((real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
       ==> (?(N:num).
                !(n:num).
                    (n:num) >= (N:num)
                    ==> (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real)
                         ((real_div:real->real->real)
                          ((f:num->real) (n:num))
                         ((g:num->real) (n:num)))
                        (k:real)))
                        (e:real)))
      ==> (?(N:num).
               !(n:num).
                   (n:num) >= (N:num)
                   ==> (real_lt:real->real->bool)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real)
                        ((real_div:real->real->real)
                         ((real_neg:real->real)
                         ((f:num->real) (n:num)))
                        ((real_neg:real->real) ((g:num->real) (n:num))))
                       (k:real)))
                       (e:real)) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),5,7,7,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (ISPEC (parse_term "e:real")))),5,7,14;
    (!(e:real).
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
         ==> (?(N:num).
                  !(n:num).
                      (n:num) >= (N:num)
                      ==> (real_lt:real->real->bool)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real)
                           ((real_div:real->real->real)
                            ((f:num->real) (n:num))
                           ((g:num->real) (n:num)))
                          (k:real)))
                          (e:real)))
    ==> (!(e:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real)
             ==> (?(N:num).
                      !(n:num).
                          (n:num) >= (N:num)
                          ==> (real_lt:real->real->bool)
                              ((real_abs:real->real)
                              ((real_sub:real->real->real)
                               ((real_div:real->real->real)
                                ((real_neg:real->real)
                                ((f:num->real) (n:num)))
                               ((real_neg:real->real)
                               ((g:num->real) (n:num))))
                              (k:real)))
                              (e:real))) [15]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (fun x -> then_ (REPEAT STRIP_TAC) (MP_TAC x))),5,6;
    (\(n:num).
         (real_div:real->real->real) ((f:num->real) (n:num))
         ((g:num->real) (n:num))) tends_num_real
    (k:real)
    ==> (\(n:num).
             (real_div:real->real->real)
             ((real_neg:real->real) ((f:num->real) (n:num)))
             ((real_neg:real->real) ((g:num->real) (n:num)))) tends_num_real
        (k:real) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [SEQ]),5,15;
    (\(n:num).
         (real_div:real->real->real)
         ((real_neg:real->real) ((f:num->real) (n:num)))
         ((real_neg:real->real) ((g:num->real) (n:num)))) tends_num_real
    (k:real) [17]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),5,4,16;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (k:real) /\
    (\(n:num).
         (real_div:real->real->real)
         ((\(n:num). (real_neg:real->real) ((f:num->real) (n:num)))
         (n:num))
         ((\(n:num). (real_neg:real->real) ((g:num->real) (n:num)))
         (n:num))) tends_num_real
    (k:real) /\
    (mono_unbounded_above:(num->real)->bool)
    (\(n:num). (real_neg:real->real) ((g:num->real) (n:num))) [18]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [])),5,4,3,17;
    ?(g:num->real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (k:real) /\
        (\(n:num).
             (real_div:real->real->real)
             ((\(n:num). (real_neg:real->real) ((f:num->real) (n:num)))
             (n:num))
             ((g:num->real) (n:num))) tends_num_real
        (k:real) /\
        (mono_unbounded_above:(num->real)->bool) (g:num->real) [19]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "\\n. -- g n"))),5,4,3,18;
    ?(k:real) (g:num->real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (k:real) /\
        (\(n:num).
             (real_div:real->real->real)
             ((\(n:num). (real_neg:real->real) ((f:num->real) (n:num)))
             (n:num))
             ((g:num->real) (n:num))) tends_num_real
        (k:real) /\
        (mono_unbounded_above:(num->real)->bool) (g:num->real) [20]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "k"))),5,4,3,19;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC mua_quotient_limit),5,4,3,20;
  !(k:real) (f:num->real) (g:num->real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (k:real) /\
      (\(n:num).
           (real_div:real->real->real) ((f:num->real) (n:num))
           ((g:num->real) (n:num))) tends_num_real
      (k:real) /\
      (mono_unbounded_above:(num->real)->bool)
      (\(n:num). (real_neg:real->real) ((g:num->real) (n:num)))
      ==> (mono_unbounded_above:(num->real)->bool)
          (\(n:num). (real_neg:real->real) ((f:num->real) (n:num))) [21]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [mua_neg2]),21;
|miz}))]);;

(* }}} *)

(* ---------------------------------------------------------------------- *)
(*  Polynomial properties                                                 *)
(* ---------------------------------------------------------------------- *)

let normal = new_definition(
 `normal p <=> ((normalize p = p) /\ ~(p = []))`);;

let nonconstant = new_definition(
 `nonconstant p <=> normal p /\ (!x. ~(p = [x]))`);;

let NORMALIZE_SING = prove_by_refinement(
  `!x. (normalize [x] = [x]) <=> ~(x = &0)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:530:4:NORMALIZE_SING:0", {miz|forall x. normalize [x] = [x] <=> ~(x = &0) by MESON_TAC [NOT_CONS_NIL; normalize];
|miz}))]);;
(* }}} *)

let NORMALIZE_PAIR = prove_by_refinement(
  `!x y. ~(y = &0) <=> (normalize [x; y] = [x; y])`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:538:4:NORMALIZE_PAIR:0", {miz|!(x:real) (y:real).
    ~((y:real) = (real_of_num:num->real)0) =
    (normalize:(real)list->(real)list) [(x:real); (y:real)] =
    [(x:real); (y:real)] [1]
proof
  !(x:real) (y:real).
      ~((y:real) = (real_of_num:num->real)0) =
      (if (if (y:real) = (real_of_num:num->real)0
           then []
           else [(y:real)]) =
          []
       then if (x:real) = (real_of_num:num->real)0
            then []
            else [(x:real)]
       else (CONS:real->(real)list->(real)list) (x:real)
            (if (y:real) = (real_of_num:num->real)0
             then []
             else [(y:real)])) =
      [(x:real); (y:real)] [2]
  proof
    let x y be real;
    (if (y:real) = (real_of_num:num->real)0 then [] else [(y:real)]) =
    []
    ==> ~((y:real) = (real_of_num:num->real)0) =
        (if (x:real) = (real_of_num:num->real)0 then [] else [(x:real)]) =
        [(x:real); (y:real)] [3]
    proof
      assume (if (y:real) = (real_of_num:num->real)0
              then []
              else [(y:real)]) =
             [] [4];
      (y:real) = (real_of_num:num->real)0 [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC (!LIST_REWRITES)),4;
      ~((real_of_num:num->real)0 = (real_of_num:num->real)0) =
      (if (x:real) = (real_of_num:num->real)0 then [] else [(x:real)]) =
      [(x:real); (real_of_num:num->real)0] [6]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC (!LIST_REWRITES)),4;
      (y:real) = (real_of_num:num->real)0
      ==> ~((y:real) = (real_of_num:num->real)0) =
          (if (x:real) = (real_of_num:num->real)0
           then []
           else [(x:real)]) =
          [(x:real); (y:real)] [7]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN SUBST1_TAC),4,6;
    qed by MIZ3_HOL_BRANCHES [""] 2 (CLAIM (parse_term "y = &0")),4,5,7;
    ~((if (y:real) = (real_of_num:num->real)0 then [] else [(y:real)]) =
      [])
    ==> ~((y:real) = (real_of_num:num->real)0) =
        (CONS:real->(real)list->(real)list) (x:real)
        (if (y:real) = (real_of_num:num->real)0 then [] else [(y:real)]) =
        [(x:real); (y:real)] [8]
    proof
      assume ~((if (y:real) = (real_of_num:num->real)0
                then []
                else [(y:real)]) =
               []) [9];
    qed by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC (!LIST_REWRITES)),9;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [normalize; NOT_CONS_NIL]),2;
|miz}))]);;
(* }}} *)

let POLY_NORMALIZE = Miz3_inline.prove
 (`!p. poly (normalize p) = poly p`,
(* {{{ Proof *)
  ("@binding:Rqe/asym.ml:553:4:POLY_NORMALIZE:0", {miz|forall p. poly (normalize p) = poly p
proof
  (poly (normalize []) = poly []) [base] by REWRITE_TAC [normalize; poly];
  now [step]
    let h be real;
    let t be (real)list;
    assume poly (normalize t) = poly t [hyp];
    thus poly (normalize (CONS h t)) = poly (CONS h t)
    proof
      poly
      (if normalize t = []
       then if h = &0 then [] else [h]
       else CONS h (normalize t)) =
      poly (CONS h t) [sufficient]
      proof
        cases;
        suppose h = &0 [case_hyp];
          poly (if normalize t = [] then [] else CONS (&0) (normalize t)) =
          poly (CONS (&0) t) [sufficient2]
          proof
            now [first]
              assume (normalize t = []) [hyp2];
              thus poly [] = poly (CONS (&0) t)
              proof
                forall x. &0 = &0 + x * poly t x [sufficient3]
                proof
                  poly (normalize t) = poly t ==> (forall x. &0 = &0 + x * poly t x) [sufficient4]
                  proof
                    forall x. &0 = &0 + x * poly (normalize t) x [sufficient5] by (ASM_REWRITE_TAC [poly] THEN REWRITE_TAC [REAL_MUL_RZERO; REAL_ADD_LID]), case_hyp, hyp2;
                  qed by DISCH_THEN ((o) SUBST1_TAC SYM), case_hyp, hyp2, sufficient5;
                qed by UNDISCH_TAC (parse_term "poly (normalize t) = poly t"), hyp, case_hyp, hyp2, sufficient4;
              qed by ASM_REWRITE_TAC [poly; FUN_EQ_THM], hyp, case_hyp, hyp2, sufficient3;
            end;
            poly (CONS (&0) (normalize t)) = poly (CONS (&0) t) [second] by ASM_REWRITE_TAC [poly; FUN_EQ_THM], hyp;
          qed by COND_CASES_TAC, hyp, case_hyp, first, second;
        qed by ASM_REWRITE_TAC [], hyp, case_hyp, sufficient2;
        suppose ~(h = &0) [case_hyp2];
          poly (if normalize t = [] then [h] else CONS h (normalize t)) =
          poly (CONS h t) [sufficient6]
          proof
            now [first2]
              assume (normalize t = []) [hyp4];
              thus poly [h] = poly (CONS h t)
              proof
                forall x. h + x * &0 = h + x * poly t x [sufficient7]
                proof
                  poly (normalize t) = poly t
                  ==> (forall x. h + x * &0 = h + x * poly t x) [sufficient8] by (DISCH_THEN ((o) SUBST1_TAC SYM) THEN ASM_REWRITE_TAC [poly]), case_hyp2, hyp4;
                qed by UNDISCH_TAC (parse_term "poly (normalize t) = poly t"), hyp, case_hyp2, hyp4, sufficient8;
              qed by ASM_REWRITE_TAC [poly; FUN_EQ_THM], hyp, case_hyp2, hyp4, sufficient7;
            end;
            poly (CONS h (normalize t)) = poly (CONS h t) [second2] by ASM_REWRITE_TAC [poly; FUN_EQ_THM], hyp;
          qed by COND_CASES_TAC, hyp, case_hyp2, first2, second2;
        qed by ASM_REWRITE_TAC [], hyp, case_hyp2, sufficient6;
      end;
    qed by REWRITE_TAC [normalize; poly], sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}));;
(* }}} *)

let NORMAL_CONS = prove_by_refinement(
 `!h t. normal t ==> normal (CONS h t)`,
 (* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:564:4:NORMAL_CONS:0", {miz|forall h t. normal t ==> normal (CONS h t)
proof
  forall h t.
      normalize t = t /\ ~(t = [])
      ==> (if normalize t = []
           then if h = &0 then [] else [h]
           else CONS h (normalize t)) =
          CONS h t /\
          ~(CONS h t = []) [sufficient]
  proof
    now [first]
      let h be real;
      let t be (real)list;
      assume normalize t = t [hyp];
      assume ~(t = []) [hyp2];
      thus (if normalize t = []
       then if h = &0 then [] else [h]
       else CONS h (normalize t)) =
      CONS h t by ASM_REWRITE_TAC [], hyp, hyp2;
    end;
    now [second]
      let h be real;
      let t be (real)list;
      assume normalize t = t [hyp3];
      assume ~(t = []) [hyp4];
      assume (CONS h t = []) [hyp5];
      thus false by ASM_MESON_TAC [NOT_CONS_NIL], hyp3, hyp4, hyp5;
    end;
  qed by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [normal; normalize], sufficient;
|miz}))]);;
(* }}} *)

let NORMAL_TAIL = prove_by_refinement(
 `!h t. ~(t = []) /\ normal (CONS h t) ==> normal t`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:575:4:NORMAL_TAIL:0", {miz|forall h t. ~(t = []) /\ normal (CONS h t) ==> normal t
proof
  forall h t.
      ~(t = []) /\
      (if normalize t = []
       then if h = &0 then [] else [h]
       else CONS h (normalize t)) =
      CONS h t /\
      ~(CONS h t = [])
      ==> normalize t = t /\ ~(t = []) [sufficient]
  proof
    now [first]
      let h be real;
      let t be (real)list;
      assume ~(t = []) [hyp];
      assume (if normalize t = []
       then if h = &0 then [] else [h]
       else CONS h (normalize t)) =
      CONS h t [hyp2];
      assume ~(CONS h t = []) [hyp3];
      thus normalize t = t
      proof
        cases;
        suppose (normalize t = []) [case_hyp];
        qed by ASM_MESON_TAC [NOT_CONS_NIL; CONS_11], hyp, hyp2, hyp3, case_hyp;
        suppose ~(normalize t = []) [case_hyp2];
        qed by ASM_MESON_TAC [NOT_CONS_NIL; CONS_11], hyp, hyp2, hyp3, case_hyp2;
      end;
    end;
    now [second]
      let h be real;
      let t be (real)list;
      assume ~(t = []) [hyp4];
      assume (if normalize t = []
       then if h = &0 then [] else [h]
       else CONS h (normalize t)) =
      CONS h t [hyp5];
      assume ~(CONS h t = []) [hyp6];
      assume (t = []) [hyp7];
      thus false by ASM_MESON_TAC [], hyp4, hyp5, hyp6, hyp7;
    end;
  qed by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [normal; normalize], sufficient;
|miz}))]);;
(* }}} *)

let NORMAL_LAST_NONZERO = prove_by_refinement(
 `!p. normal p ==> ~(LAST p = &0)`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:587:4:NORMAL_LAST_NONZERO:0", {miz|forall p. normal p ==> ~(LAST p = &0)
proof
  normal [] ==> ~(LAST [] = &0) [base] by ASM_MESON_TAC [normal];
  now [step]
    let h be real;
    let t be (real)list;
    assume normal t ==> ~(LAST t = &0) [hyp];
    thus normal (CONS h t) ==> ~(LAST (CONS h t) = &0)
    proof
      cases;
      suppose (t = []) [case_hyp];
      qed by (ASM_REWRITE_TAC [normal; normalize; NOT_CONS_NIL; LAST] THEN MESON_TAC [NOT_CONS_NIL]), hyp, case_hyp;
      suppose ~(t = []) [case_hyp2];
        normal (CONS h t) ==> ~(LAST t = &0) [sufficient]
        proof
          assume normal (CONS h t) [hyp2];
          normal t [sufficient2]
          proof
            exists h. ~(t = []) /\ normal (CONS h t) [sufficient3] by ASM_MESON_TAC [], hyp, case_hyp2, hyp2;
          qed by MATCH_MP_TAC NORMAL_TAIL, sufficient3;
        qed by FIRST_ASSUM MATCH_MP_TAC, hyp, case_hyp2, hyp2, sufficient2;
      qed by ASM_REWRITE_TAC [LAST; NOT_CONS_NIL], hyp, case_hyp2, sufficient;
    end;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))]);;

(* }}} *)

let NORMAL_LENGTH = prove_by_refinement(
  `!p. normal p ==> 0 < LENGTH p`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:607:4:NORMAL_LENGTH:0", {miz|forall p. normal p ==> 0 < LENGTH p by MESON_TAC [normal; LENGTH_0; ARITH_RULE (parse_term "~(n = 0) <=> 0 < n")];
|miz}))]);;

(* }}} *)

let NORMAL_LAST_LENGTH = prove_by_refinement(
  `!p. 0 < LENGTH p /\ ~(LAST p = &0) ==> normal p`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:617:4:NORMAL_LAST_LENGTH:0", {miz|forall p. 0 < LENGTH p /\ ~(LAST p = &0) ==> normal p
proof
  0 < LENGTH ([] :(real)list) /\ ~(LAST ([] :(real)list) = &0)
  ==> normal ([] :(real)list) [base] by MESON_TAC [LENGTH; LT_REFL];
  now [step]
    let h be real;
    let t be (real)list;
    assume 0 < LENGTH t /\ ~(LAST t = &0) ==> normal t [hyp];
    thus 0 < LENGTH (CONS h t) /\ ~(LAST (CONS h t) = &0) ==> normal (CONS h t)
    proof
      assume 0 < LENGTH (CONS h t) /\ ~(LAST (CONS h t) = &0) [hyp2];
      0 < LENGTH (CONS h t) [part] by MESON_TAC, hyp2;
      ~(LAST (CONS h t) = &0) [part2] by MESON_TAC, hyp2;
      cases;
      suppose (t = []) [case_hyp];
      qed by (ASM_REWRITE_TAC [normal; NORMALIZE_SING; NOT_CONS_NIL] THEN ASM_MESON_TAC [LAST]), hyp, part, part2, case_hyp;
      suppose ~(t = []) [case_hyp2];
        normal t [sufficient]
        proof
          0 < LENGTH t /\ ~(LAST t = &0) [sufficient2]
          proof
            thus 0 < LENGTH t by ASM_MESON_TAC [LENGTH_0; ARITH_RULE (parse_term "~(n = 0) <=> 0 < n")], hyp, part, part2, case_hyp2;
            thus ~(LAST t = &0) by ASM_MESON_TAC [LAST_CONS], hyp, part, part2, case_hyp2;
          end;
        qed by FIRST_ASSUM MATCH_MP_TAC, hyp, part, part2, case_hyp2, sufficient2;
      qed by MATCH_MP_TAC NORMAL_CONS, sufficient;
    end;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))]);;

(* }}} *)

let NORMAL_ID = prove_by_refinement(
 `!p. normal p <=> 0 < LENGTH p /\ ~(LAST p = &0)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:637:4:NORMAL_ID:0", {miz|forall p. normal p <=> 0 < LENGTH p /\ ~(LAST p = &0) by MESON_TAC [NORMAL_LAST_LENGTH; NORMAL_LENGTH; NORMAL_LAST_NONZERO];
|miz}))]);;
(* }}} *)

let LIM_POLY2 = prove_by_refinement(
  `!p. normal p ==> (\n. poly p (&n) / (LAST p * &n pow (degree p))) --> &1`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:645:4:LIM_POLY2:0", {miz|forall p.
    normal p ==> (\n. poly p (&n) / (LAST p * &n pow degree p)) --> &1
proof
  let p be (real)list;
  assume normal p [hyp];
  (\n. poly p (&n) / (LAST p * &n pow PRE (LENGTH (normalize p)))) --> &1 [sufficient]
  proof
    normalize p = p [first] by ASM_MESON_TAC [normal], hyp;
    normalize p = p
    ==> (\n. poly p (&n) / (LAST p * &n pow PRE (LENGTH (normalize p)))) -->
        &1 [second]
    proof
      (\n. poly p (&n) / (LAST p * &n pow PRE (LENGTH p))) --> &1 [sufficient2]
      proof
        0 < LENGTH p /\ ~(LAST p = &0) [sufficient3] by ASM_MESON_TAC [NORMAL_ID], hyp;
      qed by MATCH_MP_TAC LIM_POLY, sufficient3;
    qed by DISCH_THEN SUBST1_TAC, hyp, sufficient2;
  qed by CLAIM (parse_term "normalize p = p"), hyp, first, second;
qed by REWRITE_TAC [degree], sufficient;
|miz}))]);;

(* }}} *)

let POW_UNB = prove_by_refinement(
  `!k. 0 < k ==> mono_unbounded_above (\n. (&n) pow k)`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:661:4:POW_UNB:0", {miz|forall k. 0 < k ==> mono_unbounded_above (\n. &n pow k)
proof
  forall k.
      0 < k ==> (forall c. exists N. forall n. N <= n ==> c < &n pow k) [sufficient]
  proof
    let k be num;
    assume 0 < k [hyp];
    let c be real;
    (exists n. max (&1) c < &n)
    ==> (exists N. forall n. N <= n ==> c < &n pow k) [sufficient2]
    proof
      assume exists n. max (&1) c < &n [given];
      consider n such that max (&1) c < &n [given_fact] by MESON_TAC, given;
      take n;
      let n' be num;
      assume n <= n' [hyp2];
      exists y. c < y /\ y <= &n' pow k [sufficient3]
      proof
        take &n;
        thus c < &n
        proof
          exists y. c <= y /\ y < &n [sufficient9]
          proof
            take max (&1) c;
          qed by ASM_MESON_TAC [REAL_MAX_MAX], hyp, given_fact, hyp2;
        qed by MATCH_MP_TAC REAL_LET_TRANS, sufficient9;
        thus &n <= &n' pow k
        proof
          exists y. &n <= y /\ y <= &n' pow k [sufficient4]
          proof
            take &n';
            thus &n <= &n' by ASM_MESON_TAC [REAL_LE], hyp, given_fact, hyp2;
            thus &n' <= &n' pow k
            proof
              &n' pow 1 <= &n' pow k [sufficient5]
              proof
                &1 <= &n' /\ 1 <= k [sufficient6]
                proof
                  thus &1 <= &n'
                  proof
                    exists y. &1 <= y /\ y <= &n' [sufficient7]
                    proof
                      take max (&1) c;
                      thus &1 <= max (&1) c by ASM_MESON_TAC [REAL_MAX_MAX], hyp, given_fact, hyp2;
                      thus max (&1) c <= &n'
                      proof
                        exists y. max (&1) c <= y /\ y <= &n' [sufficient8]
                        proof
                          take &n;
                        qed by ASM_MESON_TAC ((!REAL_REWRITES) @ [REAL_LE; REAL_LT_LE]), hyp, given_fact, hyp2;
                      qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient8;
                    end;
                  qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient7;
                  thus 1 <= k by (EVERY_ASSUM MP_TAC THEN ARITH_TAC), hyp, given_fact, hyp2;
                end;
              qed by MATCH_MP_TAC REAL_POW_MONO, sufficient6;
            qed by CONV_TAC
              (LAND_CONV (ONCE_REWRITE_CONV [REAL_ARITH (parse_term "x = x pow 1")])), hyp, given_fact, hyp2, sufficient5;
          end;
        qed by MATCH_MP_TAC REAL_LE_TRANS, sufficient4;
      end;
    qed by MATCH_MP_TAC REAL_LTE_TRANS, sufficient3;
  qed by MP_TAC (ISPEC (parse_term "max (&1) c") REAL_ARCH_SIMPLE_LT), hyp, sufficient2;
qed by REWRITE_TAC [mono_unbounded_above], sufficient;
|miz}))]);;

(* }}} *)

let POW_UNB_CON = prove_by_refinement(
  `!k a. 0 < k /\ &0 < a ==> mono_unbounded_above (\n. a * (&n) pow k)`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:696:4:POW_UNB_CON:0", {miz|!(k:num) (a:real).
    0 < (k:num) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (a:real)
    ==> (mono_unbounded_above:(num->real)->bool)
        (\(n:num).
             (real_mul:real->real->real) (a:real)
             ((real_pow:real->num->real)
              ((real_of_num:num->real)(n:num))
             (k:num))) [1]
proof
  !(c:real) (a:real) (k:num).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (a:real)
      ==> 0 < (k:num)
      ==> (?(N:num).
               !(n:num).
                   (N:num) <= (n:num)
                   ==> (real_lt:real->real->bool) (c:real)
                       ((real_mul:real->real->real) (a:real)
                       ((real_pow:real->num->real)
                        ((real_of_num:num->real)(n:num))
                       (k:num)))) [2]
  proof
    let c a be real;
    let k be num;
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (a:real) [3];
    assume 0 < (k:num) [4];
    !(N:num).
        (!(n:num).
             (N:num) <= (n:num)
             ==> (real_lt:real->real->bool)
                 ((real_mul:real->real->real)
                  ((real_inv:real->real) (a:real))
                 (c:real))
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(n:num))
                 (k:num)))
        ==> (?(N:num).
                 !(n:num).
                     (N:num) <= (n:num)
                     ==> (real_lt:real->real->bool) (c:real)
                         ((real_mul:real->real->real) (a:real)
                         ((real_pow:real->num->real)
                          ((real_of_num:num->real)(n:num))
                         (k:num)))) [5]
    proof
      let N be num;
      assume !(n:num).
                 (N:num) <= (n:num)
                 ==> (real_lt:real->real->bool)
                     ((real_mul:real->real->real)
                      ((real_inv:real->real) (a:real))
                     (c:real))
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(n:num))
                     (k:num)) [6];
      !(n:num).
          (N:num) <= (n:num)
          ==> (real_lt:real->real->bool) (c:real)
              ((real_mul:real->real->real) (a:real)
              ((real_pow:real->num->real)
               ((real_of_num:num->real)(n:num))
              (k:num))) [7]
      proof
        let n be num;
        (real_lt:real->real->bool)
        ((real_mul:real->real->real) ((real_inv:real->real) (a:real))
        (c:real))
        ((real_pow:real->num->real) ((real_of_num:num->real)(n:num))
        (k:num))
        ==> (real_lt:real->real->bool) (c:real)
            ((real_mul:real->real->real) (a:real)
            ((real_pow:real->num->real)
             ((real_of_num:num->real)(n:num))
            (k:num))) [8]
        proof
          assume (real_lt:real->real->bool)
                 ((real_mul:real->real->real)
                 ((real_inv:real->real) (a:real))
                 (c:real))
                 ((real_pow:real->num->real)
                 ((real_of_num:num->real)(n:num))
                 (k:num)) [9];
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (a:real)
          ==> (real_lt:real->real->bool)
              ((real_mul:real->real->real)
               ((real_inv:real->real) (a:real))
              (c:real))
              ((real_pow:real->num->real)
               ((real_of_num:num->real)(n:num))
              (k:num))
          ==> ~((a:real) = (real_of_num:num->real)0) [10]
            by MIZ3_HOL_CONTEXT ["Z-0"; ""] (REAL_ARITH_TAC),3,9;
          ~((a:real) = (real_of_num:num->real)0) [11]
            by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (EVERY_ASSUM MP_TAC),3,9,10;
          (real_mul:real->real->real) ((real_inv:real->real) (a:real))
          (a:real) =
          (real_of_num:num->real)1 [12]
            by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (MATCH_MP_TAC REAL_MUL_LINV),3,9,11;
          (real_mul:real->real->real) ((real_inv:real->real) (a:real))
          (a:real) =
          (real_of_num:num->real)1
          ==> (real_lt:real->real->bool) (c:real)
              ((real_mul:real->real->real) (a:real)
              ((real_pow:real->num->real)
               ((real_of_num:num->real)(n:num))
              (k:num))) [13]
          proof
            assume (real_mul:real->real->real)
                   ((real_inv:real->real) (a:real))
                   (a:real) =
                   (real_of_num:num->real)1 [14];
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_inv:real->real) (a:real)) [15]
              by MIZ3_HOL_CONTEXT ["Z-0"; ""; ""] (ASM_MESON_TAC [REAL_LT_INV]),3,9,14;
            (real_lt:real->real->bool)
            ((real_mul:real->real->real)
             ((real_inv:real->real) (a:real))
            (c:real))
            ((real_mul:real->real->real)
             ((real_inv:real->real) (a:real))
            ((real_mul:real->real->real) (a:real)
            ((real_pow:real->num->real)
             ((real_of_num:num->real)(n:num))
            (k:num)))) [16]
              by MIZ3_HOL_CONTEXT ["Z-0"; ""; ""] (ASM_REWRITE_TAC [REAL_MUL_ASSOC; REAL_MUL_LID]),3,9,14;
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_inv:real->real) (a:real)) /\
            (real_lt:real->real->bool)
            ((real_mul:real->real->real)
             ((real_inv:real->real) (a:real))
            (c:real))
            ((real_mul:real->real->real)
             ((real_inv:real->real) (a:real))
            ((real_mul:real->real->real) (a:real)
            ((real_pow:real->num->real)
             ((real_of_num:num->real)(n:num))
            (k:num)))) [17]
              by MIZ3_HOL_BRANCHES ["Z-0"; ""; ""] 2 (CONJ_TAC),3,9,14,15,16;
            ?(x:real).
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (x:real) /\
                (real_lt:real->real->bool)
                ((real_mul:real->real->real) (x:real) (c:real))
                ((real_mul:real->real->real) (x:real)
                ((real_mul:real->real->real) (a:real)
                ((real_pow:real->num->real)
                 ((real_of_num:num->real)(n:num))
                (k:num)))) [18]
              by MIZ3_HOL_BRANCHES ["Z-0"; ""; ""] 1 (EXISTS_TAC (parse_term "inv a")),3,9,14,17;
          qed
            by MIZ3_HOL_BRANCHES ["Z-0"; ""; ""] 1 (MATCH_MP_TAC REAL_LT_LCANCEL_IMP),3,9,14,18;
        qed
          by MIZ3_HOL_BRANCHES ["Z-0"; ""] 2 (CLAIM (parse_term "inv a * a = &1")),3,9,12,13;
      qed
        by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (DISCH_THEN (fun x -> POP_ASSUM (fun y -> ASSUME_TAC (MATCH_MP y x)))),3,6,8;
    qed
      by MIZ3_HOL_BRANCHES ["Z-0"; ""] 1 (EXISTS_TAC (parse_term "N")),3,6,7;
    (?(N:num).
         !(n:num).
             (N:num) <= (n:num)
             ==> (real_lt:real->real->bool)
                 ((real_mul:real->real->real)
                  ((real_inv:real->real) (a:real))
                 (c:real))
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(n:num))
                 (k:num)))
    ==> (?(N:num).
             !(n:num).
                 (N:num) <= (n:num)
                 ==> (real_lt:real->real->bool) (c:real)
                     ((real_mul:real->real->real) (a:real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(n:num))
                     (k:num)))) [19]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (STRIP_TAC),3,5;
    (!(c:real).
         ?(N:num).
             !(n:num).
                 (N:num) <= (n:num)
                 ==> (real_lt:real->real->bool) (c:real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(n:num))
                     (k:num)))
    ==> (?(N:num).
             !(n:num).
                 (N:num) <= (n:num)
                 ==> (real_lt:real->real->bool) (c:real)
                     ((real_mul:real->real->real) (a:real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(n:num))
                     (k:num)))) [20]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (DISCH_THEN ((o) MP_TAC (ISPEC (parse_term "inv a * c")))),3,19;
    (mono_unbounded_above:(num->real)->bool)
    (\(n:num).
         (real_pow:real->num->real) ((real_of_num:num->real)(n:num))
         (k:num))
    ==> (?(N:num).
             !(n:num).
                 (N:num) <= (n:num)
                 ==> (real_lt:real->real->bool) (c:real)
                     ((real_mul:real->real->real) (a:real)
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(n:num))
                     (k:num)))) [21]
      by MIZ3_HOL_BRANCHES ["Z-0"] 1 (REWRITE_TAC [mono_unbounded_above]),3,20;
    ?(N:num).
        !(n:num).
            (N:num) <= (n:num)
            ==> (real_lt:real->real->bool) (c:real)
                ((real_mul:real->real->real) (a:real)
                ((real_pow:real->num->real)
                 ((real_of_num:num->real)(n:num))
                (k:num))) [22]
      by MIZ3_HOL_BRANCHES ["Z-0"; "Z-1"] 1 (POP_ASSUM (fun x -> MP_TAC (MATCH_MP POW_UNB x))),3,4,21;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (LABEL_ALL_TAC),4,3,22;
  !(k:num) (a:real).
      0 < (k:num)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (a:real)
      ==> (!(c:real).
               ?(N:num).
                   !(n:num).
                       (N:num) <= (n:num)
                       ==> (real_lt:real->real->bool) (c:real)
                           ((real_mul:real->real->real) (a:real)
                           ((real_pow:real->num->real)
                            ((real_of_num:num->real)(n:num))
                           (k:num)))) [23]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [mono_unbounded_above; AND_IMP_THM]),23;
|miz}))]);;

(* }}} *)

let POW_UNBB_CON = prove_by_refinement(
  `!k a. 0 < k /\ a < &0 ==> mono_unbounded_below (\n. a * (&n) pow k)`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:725:4:POW_UNBB_CON:0", {miz|!(k:num) (a:real).
    0 < (k:num) /\
    (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0)
    ==> (mono_unbounded_below:(num->real)->bool)
        (\(n:num).
             (real_mul:real->real->real) (a:real)
             ((real_pow:real->num->real)
              ((real_of_num:num->real)(n:num))
             (k:num))) [1]
proof
  !(a:real) (k:num).
      (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0)
      ==> 0 < (k:num)
      ==> (mono_unbounded_above:(num->real)->bool)
          (\(n:num).
               (real_mul:real->real->real)
               ((real_neg:real->real) (a:real))
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               (k:num))) [2]
  proof
    let a be real;
    let k be num;
    assume (real_lt:real->real->bool) (a:real)
           ((real_of_num:num->real)0) [3];
    assume 0 < (k:num) [4];
    (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_neg:real->real) (a:real)) [5]
      by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),4;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real) (a:real)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),4,3,5;
    0 < (k:num) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real) (a:real)) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (STRIP_TAC),4,3,4,6;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC POW_UNB_CON),4,3,7;
  !(k:num) (a:real).
      0 < (k:num) /\
      (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0)
      ==> (mono_unbounded_above:(num->real)->bool)
          (\(n:num).
               (real_mul:real->real->real)
               ((real_neg:real->real) (a:real))
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               (k:num))) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [mua_neg2; ARITH_RULE (parse_term "--(x * y) = -- x * y")]),8;
|miz}))]);;

(* }}} *)

let POLY_SING = prove_by_refinement(
  `!x y. poly [x] y = x`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:740:4:POLY_SING:0", {miz|forall x y. poly [x] y = x by (REWRITE_TAC [poly] THEN REAL_ARITH_TAC);
|miz}))]);;
(* }}} *)

let POLY_LAST_GT = prove_by_refinement(
  `!p. normal p /\ (?X. !x. X < x ==> &0 < poly p x) ==> &0 < LAST p`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:749:4:POLY_LAST_GT:0", {miz|!(p:(real)list).
    (normal:(real)list->bool) (p:(real)list) /\
    (?(X:real).
         !(x:real).
             (real_lt:real->real->bool) (X:real) (x:real)
             ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (x:real)))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((LAST:(real)list->real) (p:(real)list)) [1]
proof
  let p be (real)list;
  (LENGTH:(real)list->num) (p:(real)list) = 1
  ==> (normal:(real)list->bool) (p:(real)list) /\
      (?(X:real).
           !(x:real).
               (real_lt:real->real->bool) (X:real) (x:real)
               ==> (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (x:real)))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((LAST:(real)list->real) (p:(real)list)) [2]
  proof
    assume (LENGTH:(real)list->num) (p:(real)list) = 1 [3];
    (?(x:real). (p:(real)list) = [(x:real)])
    ==> (normal:(real)list->bool) (p:(real)list) /\
        (?(X:real).
             !(x:real).
                 (real_lt:real->real->bool) (X:real) (x:real)
                 ==> (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (x:real)))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((LAST:(real)list->real) (p:(real)list)) [4]
    proof
      assume ?(x:real). (p:(real)list) = [(x:real)] [5];
      !(x:real).
          (p:(real)list) = [(x:real)]
          ==> (normal:(real)list->bool) (p:(real)list) /\
              (?(X:real).
                   !(x:real).
                       (real_lt:real->real->bool) (X:real) (x:real)
                       ==> (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((poly:(real)list->real->real)
                            (p:(real)list)
                           (x:real)))
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((LAST:(real)list->real) (p:(real)list)) [6]
      proof
        let x be real;
        assume (p:(real)list) = [(x:real)] [7];
        !(X:real).
            (!(x':real).
                 (real_lt:real->real->bool) (X:real) (x':real)
                 ==> (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     (x:real))
            ==> (normal:(real)list->bool) [(x:real)]
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                (x:real) [8]
        proof
          let X be real;
          assume !(x':real).
                     (real_lt:real->real->bool) (X:real) (x':real)
                     ==> (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         (x:real) [9];
          assume (normal:(real)list->bool) [(x:real)] [10];
          (real_lt:real->real->bool) (X:real)
          ((real_add:real->real->real) (X:real)
          ((real_of_num:num->real)1)) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),7,10,9;
          ?(x':real). (real_lt:real->real->bool) (X:real) (x':real) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "X + &1")),7,10,9,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),7,10,9,12;
        (normal:(real)list->bool) [(x:real)] /\
        (?(X:real).
             !(x':real).
                 (real_lt:real->real->bool) (X:real) (x':real)
                 ==> (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     (x:real))
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (x:real) [13]
          by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),7,8;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LAST_SING; POLY_SING]),7,13;
      (?(x:real). (p:(real)list) = [(x:real)])
      ==> (normal:(real)list->bool) (p:(real)list) /\
          (?(X:real).
               !(x:real).
                   (real_lt:real->real->bool) (X:real) (x:real)
                   ==> (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((poly:(real)list->real->real) (p:(real)list)
                       (x:real)))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((LAST:(real)list->real) (p:(real)list)) [14]
        by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),5,14;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [LENGTH_1])),3,4;
  ~((LENGTH:(real)list->num) (p:(real)list) = 1)
  ==> (normal:(real)list->bool) (p:(real)list) /\
      (?(X:real).
           !(x:real).
               (real_lt:real->real->bool) (X:real) (x:real)
               ==> (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (x:real)))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((LAST:(real)list->real) (p:(real)list)) [15]
  proof
    assume ~((LENGTH:(real)list->num) (p:(real)list) = 1) [16];
    (normal:(real)list->bool) (p:(real)list)
    ==> (\(n:num).
             (real_div:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list)
             ((real_of_num:num->real)(n:num)))
             ((real_mul:real->real->real)
              ((LAST:(real)list->real) (p:(real)list))
             ((real_pow:real->num->real)
              ((real_of_num:num->real)(n:num))
             ((degree:(real)list->num) (p:(real)list))))) tends_num_real
        (real_of_num:num->real)1
    ==> (?(X:real).
             !(x:real).
                 (real_lt:real->real->bool) (X:real) (x:real)
                 ==> (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (x:real)))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((LAST:(real)list->real) (p:(real)list)) [17]
    proof
      assume (normal:(real)list->bool) (p:(real)list) [18];
      !(X:real).
          (!(x:real).
               (real_lt:real->real->bool) (X:real) (x:real)
               ==> (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (x:real)))
          ==> (\(n:num).
                   (real_div:real->real->real)
                   ((poly:(real)list->real->real) (p:(real)list)
                   ((real_of_num:num->real)(n:num)))
                   ((real_mul:real->real->real)
                    ((LAST:(real)list->real) (p:(real)list))
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(n:num))
                   ((degree:(real)list->num) (p:(real)list))))) tends_num_real
              (real_of_num:num->real)1
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((LAST:(real)list->real) (p:(real)list)) [19]
      proof
        let X be real;
        assume !(x:real).
                   (real_lt:real->real->bool) (X:real) (x:real)
                   ==> (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((poly:(real)list->real->real) (p:(real)list)
                       (x:real)) [20];
        assume (\(n:num).
                    (real_div:real->real->real)
                    ((poly:(real)list->real->real) (p:(real)list)
                    ((real_of_num:num->real)(n:num)))
                    ((real_mul:real->real->real)
                     ((LAST:(real)list->real) (p:(real)list))
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)(n:num))
                    ((degree:(real)list->num) (p:(real)list))))) tends_num_real
               (real_of_num:num->real)1 [21];
        (real_of_num:num->real)0 =
        (LAST:(real)list->real) (p:(real)list)
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((LAST:(real)list->real) (p:(real)list)) [22]
        proof
          assume (real_of_num:num->real)0 =
                 (LAST:(real)list->real) (p:(real)list) [23];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [NORMAL_ID]),16,18,21,20,23;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((LAST:(real)list->real) (p:(real)list)) \/
        (real_lt:real->real->bool)
        ((LAST:(real)list->real) (p:(real)list))
        ((real_of_num:num->real)0)
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((LAST:(real)list->real) (p:(real)list)) [24]
        proof
          assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((LAST:(real)list->real) (p:(real)list)) \/
                 (real_lt:real->real->bool)
                 ((LAST:(real)list->real) (p:(real)list))
                 ((real_of_num:num->real)0) [25];
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((LAST:(real)list->real) (p:(real)list))
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((LAST:(real)list->real) (p:(real)list)) [26]
          proof
            assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                   ((LAST:(real)list->real) (p:(real)list)) [27];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (FIRST_ASSUM MATCH_ACCEPT_TAC),16,18,21,20,27;
          (real_lt:real->real->bool)
          ((LAST:(real)list->real) (p:(real)list))
          ((real_of_num:num->real)0)
          ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((LAST:(real)list->real) (p:(real)list)) [28]
          proof
            assume (real_lt:real->real->bool)
                   ((LAST:(real)list->real) (p:(real)list))
                   ((real_of_num:num->real)0) [29];
            (normalize:(real)list->(real)list) (p:(real)list) =
            (p:(real)list) [30]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [normal]),16,18,21,20,29;
            ~((LENGTH:(real)list->num) (p:(real)list) = 0) [31]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [normal; LENGTH_EQ_NIL]),16,18,21,20,29;
            ~((LENGTH:(real)list->num) (p:(real)list) = 1)
            ==> ~((LENGTH:(real)list->num) (p:(real)list) = 0)
            ==> 0 <
                (PRE:num->num)
                ((LENGTH:(real)list->num) (p:(real)list)) [32]
              by MIZ3_HOL_CONTEXT ["Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (ARITH_TAC),16,18,21,20,29;
            ~((LENGTH:(real)list->num) (p:(real)list) = 0)
            ==> 0 <
                (PRE:num->num)
                ((LENGTH:(real)list->num) (p:(real)list)) [33]
              by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-4" MP_TAC),16,18,21,20,29,32;
            0 <
            (PRE:num->num) ((LENGTH:(real)list->num) (p:(real)list)) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CLAIM (parse_term "~(LENGTH p = 0)")),16,18,21,20,29,31,33;
            (normalize:(real)list->(real)list) (p:(real)list) =
            (p:(real)list)
            ==> 0 <
                (PRE:num->num)
                ((LENGTH:(real)list->num)
                ((normalize:(real)list->(real)list) (p:(real)list))) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),16,18,21,20,29,34;
            0 <
            (PRE:num->num)
            ((LENGTH:(real)list->num)
            ((normalize:(real)list->(real)list) (p:(real)list))) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CLAIM (parse_term "normalize p = p")),16,18,21,20,29,30,35;
            0 <
            (PRE:num->num)
            ((LENGTH:(real)list->num)
            ((normalize:(real)list->(real)list) (p:(real)list))) /\
            (real_lt:real->real->bool)
            ((LAST:(real)list->real) (p:(real)list))
            ((real_of_num:num->real)0) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),16,18,21,20,29,36,29;
            0 < (degree:(real)list->num) (p:(real)list) /\
            (real_lt:real->real->bool)
            ((LAST:(real)list->real) (p:(real)list))
            ((real_of_num:num->real)0) [38]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [degree]),16,18,21,20,29,37;
            (mono_unbounded_below:(num->real)->bool)
            (\(n:num).
                 (real_mul:real->real->real)
                 ((LAST:(real)list->real) (p:(real)list))
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(n:num))
                 ((degree:(real)list->num) (p:(real)list)))) [39]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC POW_UNBB_CON),16,18,21,20,29,38;
            (mono_unbounded_below:(num->real)->bool)
            (\(n:num).
                 (real_mul:real->real->real)
                 ((LAST:(real)list->real) (p:(real)list))
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(n:num))
                 ((degree:(real)list->num) (p:(real)list))))
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((LAST:(real)list->real) (p:(real)list)) [40]
            proof
              assume (mono_unbounded_below:(num->real)->bool)
                     (\(n:num).
                          (real_mul:real->real->real)
                          ((LAST:(real)list->real) (p:(real)list))
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)(n:num))
                          ((degree:(real)list->num) (p:(real)list)))) [41];
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_of_num:num->real)1) [42]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),16,18,21,20,29,41;
              (\(n:num).
                   (real_div:real->real->real)
                   ((poly:(real)list->real->real) (p:(real)list)
                   ((real_of_num:num->real)(n:num)))
                   ((\(n:num).
                         (real_mul:real->real->real)
                         ((LAST:(real)list->real) (p:(real)list))
                         ((real_pow:real->num->real)
                          ((real_of_num:num->real)(n:num))
                         ((degree:(real)list->num) (p:(real)list))))
                   (n:num))) tends_num_real
              (real_of_num:num->real)1 [43]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),16,18,21,20,29,41,21;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_of_num:num->real)1) /\
              (\(n:num).
                   (real_div:real->real->real)
                   ((poly:(real)list->real->real) (p:(real)list)
                   ((real_of_num:num->real)(n:num)))
                   ((\(n:num).
                         (real_mul:real->real->real)
                         ((LAST:(real)list->real) (p:(real)list))
                         ((real_pow:real->num->real)
                          ((real_of_num:num->real)(n:num))
                         ((degree:(real)list->num) (p:(real)list))))
                   (n:num))) tends_num_real
              (real_of_num:num->real)1 /\
              (mono_unbounded_below:(num->real)->bool)
              (\(n:num).
                   (real_mul:real->real->real)
                   ((LAST:(real)list->real) (p:(real)list))
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(n:num))
                   ((degree:(real)list->num) (p:(real)list)))) [44]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 3 (REPEAT STRIP_TAC)),16,18,21,20,29,41,42,43,41;
              ?(g:num->real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_of_num:num->real)1) /\
                  (\(n:num).
                       (real_div:real->real->real)
                       ((poly:(real)list->real->real) (p:(real)list)
                       ((real_of_num:num->real)(n:num)))
                       ((g:num->real) (n:num))) tends_num_real
                  (real_of_num:num->real)1 /\
                  (mono_unbounded_below:(num->real)->bool)
                  (g:num->real) [45]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(\\n. LAST p * &n pow degree p)")),16,18,21,20,29,41,44;
              ?(k:real) (g:num->real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (k:real) /\
                  (\(n:num).
                       (real_div:real->real->real)
                       ((poly:(real)list->real->real) (p:(real)list)
                       ((real_of_num:num->real)(n:num)))
                       ((g:num->real) (n:num))) tends_num_real
                  (k:real) /\
                  (mono_unbounded_below:(num->real)->bool)
                  (g:num->real) [46]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&1")),16,18,21,20,29,41,45;
              ?(k:real) (g:num->real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (k:real) /\
                  (\(n:num).
                       (real_div:real->real->real)
                       ((\(n:num).
                             (poly:(real)list->real->real)
                             (p:(real)list)
                             ((real_of_num:num->real)(n:num)))
                       (n:num))
                       ((g:num->real) (n:num))) tends_num_real
                  (k:real) /\
                  (mono_unbounded_below:(num->real)->bool)
                  (g:num->real) [47]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),16,18,21,20,29,41,46;
              (mono_unbounded_below:(num->real)->bool)
              (\(n:num).
                   (poly:(real)list->real->real) (p:(real)list)
                   ((real_of_num:num->real)(n:num))) [48]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC mua_quotient_limit_neg),16,18,21,20,29,41,47;
              !(N:num).
                  (!(n:num).
                       (N:num) <= (n:num)
                       ==> (real_lt:real->real->bool)
                           ((poly:(real)list->real->real)
                            (p:(real)list)
                           ((real_of_num:num->real)(n:num)))
                           ((real_of_num:num->real)0))
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((LAST:(real)list->real) (p:(real)list)) [49]
              proof
                let N be num;
                assume !(n:num).
                           (N:num) <= (n:num)
                           ==> (real_lt:real->real->bool)
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               ((real_of_num:num->real)(n:num)))
                               ((real_of_num:num->real)0) [50];
                !(n:num).
                    (real_le:real->real->bool) (X:real)
                    ((real_of_num:num->real)(n:num))
                    ==> (!(n:num).
                             (N:num) <= (n:num)
                             ==> (real_lt:real->real->bool)
                                 ((poly:(real)list->real->real)
                                  (p:(real)list)
                                 ((real_of_num:num->real)(n:num)))
                                 ((real_of_num:num->real)0))
                    ==> (!(x:real).
                             (real_lt:real->real->bool) (X:real)
                             (x:real)
                             ==> (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((poly:(real)list->real->real)
                                  (p:(real)list)
                                 (x:real)))
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((LAST:(real)list->real) (p:(real)list)) [51]
                proof
                  let n be num;
                  assume (real_le:real->real->bool) (X:real)
                         ((real_of_num:num->real)(n:num)) [52];
                  ((N:num) <= 1 + (nmax:num->num->num) (N:num) (n:num)
                   ==> (real_lt:real->real->bool)
                       ((poly:(real)list->real->real) (p:(real)list)
                       ((real_of_num:num->real)(1 +
                                                (nmax:num->num->num)
                                                (N:num)
                                                (n:num))))
                       ((real_of_num:num->real)0))
                  ==> (!(x:real).
                           (real_lt:real->real->bool) (X:real) (x:real)
                           ==> (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               (x:real)))
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((LAST:(real)list->real) (p:(real)list)) [53]
                  proof
                    assume (N:num) <=
                           1 + (nmax:num->num->num) (N:num) (n:num)
                           ==> (real_lt:real->real->bool)
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               ((real_of_num:num->real)(1 +
                                                        (nmax:num->num->num)
                                                        (N:num)
                                                        (n:num))))
                               ((real_of_num:num->real)0) [54];
                    ((real_lt:real->real->bool) (X:real)
                     ((real_add:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_of_num:num->real)((nmax:num->num->num)
                                              (N:num)
                                             (n:num))))
                     ==> (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((poly:(real)list->real->real) (p:(real)list)
                         ((real_add:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_of_num:num->real)((nmax:num->num->num)
                                                  (N:num)
                                                 (n:num))))))
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((LAST:(real)list->real) (p:(real)list)) [55]
                    proof
                      assume (real_lt:real->real->bool) (X:real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)1)
                             ((real_of_num:num->real)((nmax:num->num->num)
                                                      (N:num)
                                                     (n:num))))
                             ==> (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((poly:(real)list->real->real)
                                  (p:(real)list)
                                 ((real_add:real->real->real)
                                  ((real_of_num:num->real)1)
                                 ((real_of_num:num->real)((nmax:num->num->num)
                                                          (N:num)
                                                         (n:num))))) [56];
                      (N:num) <= (n:num)
                      ==> (real_lt:real->real->bool) (X:real)
                          ((real_add:real->real->real)
                           ((real_of_num:num->real)1)
                          ((real_of_num:num->real)(n:num))) [57]
                      proof
                        assume (N:num) <= (n:num) [58];
                        (real_le:real->real->bool) (X:real)
                        ((real_of_num:num->real)(n:num))
                        ==> ((N:num) <=
                             1 + (nmax:num->num->num) (N:num) (n:num)
                             ==> (real_lt:real->real->bool)
                                 ((poly:(real)list->real->real)
                                  (p:(real)list)
                                 ((real_of_num:num->real)(1 +
                                                          (nmax:num->num->num)
                                                          (N:num)
                                                          (n:num))))
                                 ((real_of_num:num->real)0))
                        ==> (N:num) <= (n:num)
                        ==> (real_lt:real->real->bool) (X:real)
                            ((real_add:real->real->real)
                             ((real_of_num:num->real)1)
                            ((real_of_num:num->real)(n:num))) [59]
                          by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),52,54,58;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EVERY_ASSUM MP_TAC),52,54,58,59;
                      ~((N:num) <= (n:num))
                      ==> (real_lt:real->real->bool) (X:real)
                          ((real_add:real->real->real)
                           ((real_of_num:num->real)1)
                          ((real_of_num:num->real)(N:num))) [60]
                      proof
                        assume ~((N:num) <= (n:num)) [61];
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)(n:num))
                        ((real_of_num:num->real)(N:num))
                        ==> (real_lt:real->real->bool) (X:real)
                            ((real_add:real->real->real)
                             ((real_of_num:num->real)1)
                            ((real_of_num:num->real)(N:num))) [62]
                        proof
                          assume (real_lt:real->real->bool)
                                 ((real_of_num:num->real)(n:num))
                                 ((real_of_num:num->real)(N:num)) [63];
                          (real_le:real->real->bool) (X:real)
                          ((real_of_num:num->real)(n:num))
                          ==> ((N:num) <=
                               1 + (nmax:num->num->num) (N:num) (n:num)
                               ==> (real_lt:real->real->bool)
                                   ((poly:(real)list->real->real)
                                    (p:(real)list)
                                   ((real_of_num:num->real)(1 +
                                                            (nmax:num->num->num)
                                                            (N:num)
                                                            (n:num))))
                                   ((real_of_num:num->real)0))
                          ==> (real_lt:real->real->bool)
                              ((real_of_num:num->real)(n:num))
                              ((real_of_num:num->real)(N:num))
                          ==> (real_lt:real->real->bool) (X:real)
                              ((real_add:real->real->real)
                               ((real_of_num:num->real)1)
                              ((real_of_num:num->real)(N:num))) [64]
                            by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),52,54,63;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EVERY_ASSUM MP_TAC),52,54,63,64;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [NOT_LE; GSYM REAL_LT])),52,54,61,62;
                      (real_lt:real->real->bool) (X:real)
                      ((real_add:real->real->real)
                       ((real_of_num:num->real)1)
                      ((real_of_num:num->real)(if (N:num) <= (n:num)
                                               then (n:num)
                                               else (N:num)))) [65]
                        by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),52,54,57,60;
                      (real_lt:real->real->bool) (X:real)
                      ((real_add:real->real->real)
                       ((real_of_num:num->real)1)
                      ((real_of_num:num->real)((nmax:num->num->num)
                                               (N:num)
                                              (n:num)))) [66]
                        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [nmax]),52,54,65;
                      (N:num) <=
                      1 +
                      (if (N:num) <= (n:num) then (n:num) else (N:num)) [67]
                        by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),52;
                      (N:num) <=
                      1 + (nmax:num->num->num) (N:num) (n:num) [68]
                        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [nmax]),52,67;
                      (real_lt:real->real->bool)
                      ((poly:(real)list->real->real) (p:(real)list)
                      ((real_of_num:num->real)(1 +
                                               (nmax:num->num->num)
                                               (N:num)
                                               (n:num))))
                      ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((poly:(real)list->real->real) (p:(real)list)
                          ((real_add:real->real->real)
                           ((real_of_num:num->real)1)
                          ((real_of_num:num->real)((nmax:num->num->num)
                                                   (N:num)
                                                  (n:num)))))
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((LAST:(real)list->real) (p:(real)list)) [69]
                        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "~(x < y /\\ y < x)"); GSYM REAL_OF_NUM_ADD]),52;
                      ((N:num) <=
                       1 + (nmax:num->num->num) (N:num) (n:num)
                       ==> (real_lt:real->real->bool)
                           ((poly:(real)list->real->real)
                            (p:(real)list)
                           ((real_of_num:num->real)(1 +
                                                    (nmax:num->num->num)
                                                    (N:num)
                                                    (n:num))))
                           ((real_of_num:num->real)0))
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((poly:(real)list->real->real) (p:(real)list)
                          ((real_add:real->real->real)
                           ((real_of_num:num->real)1)
                          ((real_of_num:num->real)((nmax:num->num->num)
                                                   (N:num)
                                                  (n:num)))))
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((LAST:(real)list->real) (p:(real)list)) [70]
                        by MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC),52,68,69;
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((poly:(real)list->real->real) (p:(real)list)
                      ((real_add:real->real->real)
                       ((real_of_num:num->real)1)
                      ((real_of_num:num->real)((nmax:num->num->num)
                                               (N:num)
                                              (n:num)))))
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((LAST:(real)list->real) (p:(real)list)) [71]
                        by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),52,54,70;
                      ((real_lt:real->real->bool) (X:real)
                       ((real_add:real->real->real)
                        ((real_of_num:num->real)1)
                       ((real_of_num:num->real)((nmax:num->num->num)
                                                (N:num)
                                               (n:num))))
                       ==> (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((poly:(real)list->real->real)
                            (p:(real)list)
                           ((real_add:real->real->real)
                            ((real_of_num:num->real)1)
                           ((real_of_num:num->real)((nmax:num->num->num)
                                                    (N:num)
                                                   (n:num))))))
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((LAST:(real)list->real) (p:(real)list)) [72]
                        by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),52,54,66,71;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM MP_TAC),52,54,56,72;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC (ISPEC (parse_term "&1 + &(nmax N n)")))),52,54,55;
                qed
                  by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) ASSUME_TAC (ISPEC (parse_term "1 + nmax N n")))),52,53;
                (?(n:num).
                     (real_le:real->real->bool) (X:real)
                     ((real_of_num:num->real)(n:num)))
                ==> (!(n:num).
                         (N:num) <= (n:num)
                         ==> (real_lt:real->real->bool)
                             ((poly:(real)list->real->real)
                              (p:(real)list)
                             ((real_of_num:num->real)(n:num)))
                             ((real_of_num:num->real)0))
                ==> (!(x:real).
                         (real_lt:real->real->bool) (X:real) (x:real)
                         ==> (real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             ((poly:(real)list->real->real)
                              (p:(real)list)
                             (x:real)))
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((LAST:(real)list->real) (p:(real)list)) [73]
                  by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),51;
                (!(n:num).
                     (N:num) <= (n:num)
                     ==> (real_lt:real->real->bool)
                         ((poly:(real)list->real->real) (p:(real)list)
                         ((real_of_num:num->real)(n:num)))
                         ((real_of_num:num->real)0))
                ==> (!(x:real).
                         (real_lt:real->real->bool) (X:real) (x:real)
                         ==> (real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             ((poly:(real)list->real->real)
                              (p:(real)list)
                             (x:real)))
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((LAST:(real)list->real) (p:(real)list)) [74]
                  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (ISPEC (parse_term "X:real") REAL_ARCH_SIMPLE)),73;
                (!(x:real).
                     (real_lt:real->real->bool) (X:real) (x:real)
                     ==> (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((poly:(real)list->real->real) (p:(real)list)
                         (x:real)))
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((LAST:(real)list->real) (p:(real)list)) [75]
                  by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (POP_ASSUM MP_TAC),16,18,21,20,29,41,50,74;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((LAST:(real)list->real) (p:(real)list)) [76]
                  by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-3" MP_TAC),16,18,21,20,29,41,50,75;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (LABEL_ALL_TAC),16,18,21,20,29,41,50,76;
              (?(N:num).
                   !(n:num).
                       (N:num) <= (n:num)
                       ==> (real_lt:real->real->bool)
                           ((poly:(real)list->real->real)
                            (p:(real)list)
                           ((real_of_num:num->real)(n:num)))
                           ((real_of_num:num->real)0))
              ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((LAST:(real)list->real) (p:(real)list)) [77]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),16,18,21,20,29,41,49;
              (!(c:real).
                   ?(N:num).
                       !(n:num).
                           (N:num) <= (n:num)
                           ==> (real_lt:real->real->bool)
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               ((real_of_num:num->real)(n:num)))
                               (c:real))
              ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((LAST:(real)list->real) (p:(real)list)) [78]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (ISPEC (parse_term "&0")))),16,18,21,20,29,41,77;
              (mono_unbounded_below:(num->real)->bool)
              (\(n:num).
                   (poly:(real)list->real->real) (p:(real)list)
                   ((real_of_num:num->real)(n:num)))
              ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((LAST:(real)list->real) (p:(real)list)) [79]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [mono_unbounded_below]),16,18,21,20,29,41,78;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "mono_unbounded_below (\\n. poly p (&n))")),16,18,21,20,29,41,48,79;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CLAIM (parse_term "mono_unbounded_below (\\n. LAST p * &n pow degree p)")),16,18,21,20,29,39,40;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (POP_ASSUM DISJ_CASES_TAC),16,18,21,20,25,26,28;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (DISJ_CASES_TAC
  (ISPECL [parse_term "&0"; parse_term "LAST (p:real list)"] REAL_LT_TOTAL)),16,18,21,20,22,24;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),16,18,19;
    (normal:(real)list->bool) (p:(real)list)
    ==> (?(X:real).
             !(x:real).
                 (real_lt:real->real->bool) (X:real) (x:real)
                 ==> (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (x:real)))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((LAST:(real)list->real) (p:(real)list)) [80]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (fun x -> then_ (MP_TAC (MATCH_MP LIM_POLY2 x)) (ASSUME_TAC x))),16,17;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [AND_IMP_THM]),16,80;
qed
  by MIZ3_HOL_BRANCHES [] 2 (CASES_ON (parse_term "LENGTH p = 1")),2,15;
|miz}))]);;

(* }}} *)

let POLY_LAST_LT = prove_by_refinement(
  `!p. normal p /\ (?X. !x. X < x ==> poly p x < &0) ==> LAST p < &0`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:821:4:POLY_LAST_LT:0", {miz|!(p:(real)list).
    (normal:(real)list->bool) (p:(real)list) /\
    (?(X:real).
         !(x:real).
             (real_lt:real->real->bool) (X:real) (x:real)
             ==> (real_lt:real->real->bool)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (x:real))
                 ((real_of_num:num->real)0))
    ==> (real_lt:real->real->bool)
        ((LAST:(real)list->real) (p:(real)list))
        ((real_of_num:num->real)0) [1]
proof
  let p be (real)list;
  (LENGTH:(real)list->num) (p:(real)list) = 1
  ==> (normal:(real)list->bool) (p:(real)list) /\
      (?(X:real).
           !(x:real).
               (real_lt:real->real->bool) (X:real) (x:real)
               ==> (real_lt:real->real->bool)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (x:real))
                   ((real_of_num:num->real)0))
  ==> (real_lt:real->real->bool)
      ((LAST:(real)list->real) (p:(real)list))
      ((real_of_num:num->real)0) [2]
  proof
    assume (LENGTH:(real)list->num) (p:(real)list) = 1 [3];
    (?(x:real). (p:(real)list) = [(x:real)])
    ==> (normal:(real)list->bool) (p:(real)list) /\
        (?(X:real).
             !(x:real).
                 (real_lt:real->real->bool) (X:real) (x:real)
                 ==> (real_lt:real->real->bool)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (x:real))
                     ((real_of_num:num->real)0))
    ==> (real_lt:real->real->bool)
        ((LAST:(real)list->real) (p:(real)list))
        ((real_of_num:num->real)0) [4]
    proof
      assume ?(x:real). (p:(real)list) = [(x:real)] [5];
      !(x:real).
          (p:(real)list) = [(x:real)]
          ==> (normal:(real)list->bool) (p:(real)list) /\
              (?(X:real).
                   !(x:real).
                       (real_lt:real->real->bool) (X:real) (x:real)
                       ==> (real_lt:real->real->bool)
                           ((poly:(real)list->real->real)
                            (p:(real)list)
                           (x:real))
                           ((real_of_num:num->real)0))
          ==> (real_lt:real->real->bool)
              ((LAST:(real)list->real) (p:(real)list))
              ((real_of_num:num->real)0) [6]
      proof
        let x be real;
        assume (p:(real)list) = [(x:real)] [7];
        !(X:real).
            (!(x':real).
                 (real_lt:real->real->bool) (X:real) (x':real)
                 ==> (real_lt:real->real->bool) (x:real)
                     ((real_of_num:num->real)0))
            ==> (normal:(real)list->bool) [(x:real)]
            ==> (real_lt:real->real->bool) (x:real)
                ((real_of_num:num->real)0) [8]
        proof
          let X be real;
          assume !(x':real).
                     (real_lt:real->real->bool) (X:real) (x':real)
                     ==> (real_lt:real->real->bool) (x:real)
                         ((real_of_num:num->real)0) [9];
          assume (normal:(real)list->bool) [(x:real)] [10];
          (real_lt:real->real->bool) (X:real)
          ((real_add:real->real->real) (X:real)
          ((real_of_num:num->real)1)) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),7,10,9;
          ?(x':real). (real_lt:real->real->bool) (X:real) (x':real) [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "X + &1")),7,10,9,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),7,10,9,12;
        (normal:(real)list->bool) [(x:real)] /\
        (?(X:real).
             !(x':real).
                 (real_lt:real->real->bool) (X:real) (x':real)
                 ==> (real_lt:real->real->bool) (x:real)
                     ((real_of_num:num->real)0))
        ==> (real_lt:real->real->bool) (x:real)
            ((real_of_num:num->real)0) [13]
          by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),7,8;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LAST_SING; POLY_SING]),7,13;
      (?(x:real). (p:(real)list) = [(x:real)])
      ==> (normal:(real)list->bool) (p:(real)list) /\
          (?(X:real).
               !(x:real).
                   (real_lt:real->real->bool) (X:real) (x:real)
                   ==> (real_lt:real->real->bool)
                       ((poly:(real)list->real->real) (p:(real)list)
                       (x:real))
                       ((real_of_num:num->real)0))
      ==> (real_lt:real->real->bool)
          ((LAST:(real)list->real) (p:(real)list))
          ((real_of_num:num->real)0) [14]
        by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),6;
    qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),5,14;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [LENGTH_1])),3,4;
  ~((LENGTH:(real)list->num) (p:(real)list) = 1)
  ==> (normal:(real)list->bool) (p:(real)list) /\
      (?(X:real).
           !(x:real).
               (real_lt:real->real->bool) (X:real) (x:real)
               ==> (real_lt:real->real->bool)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (x:real))
                   ((real_of_num:num->real)0))
  ==> (real_lt:real->real->bool)
      ((LAST:(real)list->real) (p:(real)list))
      ((real_of_num:num->real)0) [15]
  proof
    assume ~((LENGTH:(real)list->num) (p:(real)list) = 1) [16];
    (normal:(real)list->bool) (p:(real)list)
    ==> (\(n:num).
             (real_div:real->real->real)
             ((poly:(real)list->real->real) (p:(real)list)
             ((real_of_num:num->real)(n:num)))
             ((real_mul:real->real->real)
              ((LAST:(real)list->real) (p:(real)list))
             ((real_pow:real->num->real)
              ((real_of_num:num->real)(n:num))
             ((degree:(real)list->num) (p:(real)list))))) tends_num_real
        (real_of_num:num->real)1
    ==> (?(X:real).
             !(x:real).
                 (real_lt:real->real->bool) (X:real) (x:real)
                 ==> (real_lt:real->real->bool)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (x:real))
                     ((real_of_num:num->real)0))
    ==> (real_lt:real->real->bool)
        ((LAST:(real)list->real) (p:(real)list))
        ((real_of_num:num->real)0) [17]
    proof
      assume (normal:(real)list->bool) (p:(real)list) [18];
      !(X:real).
          (!(x:real).
               (real_lt:real->real->bool) (X:real) (x:real)
               ==> (real_lt:real->real->bool)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (x:real))
                   ((real_of_num:num->real)0))
          ==> (\(n:num).
                   (real_div:real->real->real)
                   ((poly:(real)list->real->real) (p:(real)list)
                   ((real_of_num:num->real)(n:num)))
                   ((real_mul:real->real->real)
                    ((LAST:(real)list->real) (p:(real)list))
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(n:num))
                   ((degree:(real)list->num) (p:(real)list))))) tends_num_real
              (real_of_num:num->real)1
          ==> (real_lt:real->real->bool)
              ((LAST:(real)list->real) (p:(real)list))
              ((real_of_num:num->real)0) [19]
      proof
        let X be real;
        assume !(x:real).
                   (real_lt:real->real->bool) (X:real) (x:real)
                   ==> (real_lt:real->real->bool)
                       ((poly:(real)list->real->real) (p:(real)list)
                       (x:real))
                       ((real_of_num:num->real)0) [20];
        assume (\(n:num).
                    (real_div:real->real->real)
                    ((poly:(real)list->real->real) (p:(real)list)
                    ((real_of_num:num->real)(n:num)))
                    ((real_mul:real->real->real)
                     ((LAST:(real)list->real) (p:(real)list))
                    ((real_pow:real->num->real)
                     ((real_of_num:num->real)(n:num))
                    ((degree:(real)list->num) (p:(real)list))))) tends_num_real
               (real_of_num:num->real)1 [21];
        (real_of_num:num->real)0 =
        (LAST:(real)list->real) (p:(real)list)
        ==> (real_lt:real->real->bool)
            ((LAST:(real)list->real) (p:(real)list))
            ((real_of_num:num->real)0) [22]
        proof
          assume (real_of_num:num->real)0 =
                 (LAST:(real)list->real) (p:(real)list) [23];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [NORMAL_ID]),16,18,21,20,23;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((LAST:(real)list->real) (p:(real)list)) \/
        (real_lt:real->real->bool)
        ((LAST:(real)list->real) (p:(real)list))
        ((real_of_num:num->real)0)
        ==> (real_lt:real->real->bool)
            ((LAST:(real)list->real) (p:(real)list))
            ((real_of_num:num->real)0) [24]
        proof
          assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((LAST:(real)list->real) (p:(real)list)) \/
                 (real_lt:real->real->bool)
                 ((LAST:(real)list->real) (p:(real)list))
                 ((real_of_num:num->real)0) [25];
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((LAST:(real)list->real) (p:(real)list))
          ==> (real_lt:real->real->bool)
              ((LAST:(real)list->real) (p:(real)list))
              ((real_of_num:num->real)0) [26]
          proof
            assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
                   ((LAST:(real)list->real) (p:(real)list)) [27];
            (normalize:(real)list->(real)list) (p:(real)list) =
            (p:(real)list) [28]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [normal]),16,18,21,20,27;
            ~((LENGTH:(real)list->num) (p:(real)list) = 0) [29]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [normal; LENGTH_EQ_NIL]),16,18,21,20,27;
            ~((LENGTH:(real)list->num) (p:(real)list) = 1)
            ==> ~((LENGTH:(real)list->num) (p:(real)list) = 0)
            ==> 0 <
                (PRE:num->num)
                ((LENGTH:(real)list->num) (p:(real)list)) [30]
              by MIZ3_HOL_CONTEXT ["Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (ARITH_TAC),16,18,21,20,27;
            ~((LENGTH:(real)list->num) (p:(real)list) = 0)
            ==> 0 <
                (PRE:num->num)
                ((LENGTH:(real)list->num) (p:(real)list)) [31]
              by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-4" MP_TAC),16,18,21,20,27,30;
            0 <
            (PRE:num->num) ((LENGTH:(real)list->num) (p:(real)list)) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CLAIM (parse_term "~(LENGTH p = 0)")),16,18,21,20,27,29,31;
            (normalize:(real)list->(real)list) (p:(real)list) =
            (p:(real)list)
            ==> 0 <
                (PRE:num->num)
                ((LENGTH:(real)list->num)
                ((normalize:(real)list->(real)list) (p:(real)list))) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),16,18,21,20,27,32;
            0 <
            (PRE:num->num)
            ((LENGTH:(real)list->num)
            ((normalize:(real)list->(real)list) (p:(real)list))) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CLAIM (parse_term "normalize p = p")),16,18,21,20,27,28,33;
            0 <
            (PRE:num->num)
            ((LENGTH:(real)list->num)
            ((normalize:(real)list->(real)list) (p:(real)list))) /\
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((LAST:(real)list->real) (p:(real)list)) [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),16,18,21,20,27,34,27;
            0 < (degree:(real)list->num) (p:(real)list) /\
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((LAST:(real)list->real) (p:(real)list)) [36]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [degree]),16,18,21,20,27,35;
            (mono_unbounded_above:(num->real)->bool)
            (\(n:num).
                 (real_mul:real->real->real)
                 ((LAST:(real)list->real) (p:(real)list))
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(n:num))
                 ((degree:(real)list->num) (p:(real)list)))) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC POW_UNB_CON),16,18,21,20,27,36;
            (mono_unbounded_above:(num->real)->bool)
            (\(n:num).
                 (real_mul:real->real->real)
                 ((LAST:(real)list->real) (p:(real)list))
                 ((real_pow:real->num->real)
                  ((real_of_num:num->real)(n:num))
                 ((degree:(real)list->num) (p:(real)list))))
            ==> (real_lt:real->real->bool)
                ((LAST:(real)list->real) (p:(real)list))
                ((real_of_num:num->real)0) [38]
            proof
              assume (mono_unbounded_above:(num->real)->bool)
                     (\(n:num).
                          (real_mul:real->real->real)
                          ((LAST:(real)list->real) (p:(real)list))
                          ((real_pow:real->num->real)
                           ((real_of_num:num->real)(n:num))
                          ((degree:(real)list->num) (p:(real)list)))) [39];
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_of_num:num->real)1) [40]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),16,18,21,20,27,39;
              (\(n:num).
                   (real_div:real->real->real)
                   ((poly:(real)list->real->real) (p:(real)list)
                   ((real_of_num:num->real)(n:num)))
                   ((\(n:num).
                         (real_mul:real->real->real)
                         ((LAST:(real)list->real) (p:(real)list))
                         ((real_pow:real->num->real)
                          ((real_of_num:num->real)(n:num))
                         ((degree:(real)list->num) (p:(real)list))))
                   (n:num))) tends_num_real
              (real_of_num:num->real)1 [41]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),16,18,21,20,27,39,21;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_of_num:num->real)1) /\
              (\(n:num).
                   (real_div:real->real->real)
                   ((poly:(real)list->real->real) (p:(real)list)
                   ((real_of_num:num->real)(n:num)))
                   ((\(n:num).
                         (real_mul:real->real->real)
                         ((LAST:(real)list->real) (p:(real)list))
                         ((real_pow:real->num->real)
                          ((real_of_num:num->real)(n:num))
                         ((degree:(real)list->num) (p:(real)list))))
                   (n:num))) tends_num_real
              (real_of_num:num->real)1 /\
              (mono_unbounded_above:(num->real)->bool)
              (\(n:num).
                   (real_mul:real->real->real)
                   ((LAST:(real)list->real) (p:(real)list))
                   ((real_pow:real->num->real)
                    ((real_of_num:num->real)(n:num))
                   ((degree:(real)list->num) (p:(real)list)))) [42]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 3 (REPEAT STRIP_TAC)),16,18,21,20,27,39,40,41,39;
              ?(g:num->real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_of_num:num->real)1) /\
                  (\(n:num).
                       (real_div:real->real->real)
                       ((poly:(real)list->real->real) (p:(real)list)
                       ((real_of_num:num->real)(n:num)))
                       ((g:num->real) (n:num))) tends_num_real
                  (real_of_num:num->real)1 /\
                  (mono_unbounded_above:(num->real)->bool)
                  (g:num->real) [43]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(\\n. LAST p * &n pow degree p)")),16,18,21,20,27,39,42;
              ?(k:real) (g:num->real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (k:real) /\
                  (\(n:num).
                       (real_div:real->real->real)
                       ((poly:(real)list->real->real) (p:(real)list)
                       ((real_of_num:num->real)(n:num)))
                       ((g:num->real) (n:num))) tends_num_real
                  (k:real) /\
                  (mono_unbounded_above:(num->real)->bool)
                  (g:num->real) [44]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&1")),16,18,21,20,27,39,43;
              ?(k:real) (g:num->real).
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  (k:real) /\
                  (\(n:num).
                       (real_div:real->real->real)
                       ((\(n:num).
                             (poly:(real)list->real->real)
                             (p:(real)list)
                             ((real_of_num:num->real)(n:num)))
                       (n:num))
                       ((g:num->real) (n:num))) tends_num_real
                  (k:real) /\
                  (mono_unbounded_above:(num->real)->bool)
                  (g:num->real) [45]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (BETA_TAC)),16,18,21,20,27,39,44;
              (mono_unbounded_above:(num->real)->bool)
              (\(n:num).
                   (poly:(real)list->real->real) (p:(real)list)
                   ((real_of_num:num->real)(n:num))) [46]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC mua_quotient_limit),16,18,21,20,27,39,45;
              !(N:num).
                  (!(n:num).
                       (N:num) <= (n:num)
                       ==> (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((poly:(real)list->real->real)
                            (p:(real)list)
                           ((real_of_num:num->real)(n:num))))
                  ==> (real_lt:real->real->bool)
                      ((LAST:(real)list->real) (p:(real)list))
                      ((real_of_num:num->real)0) [47]
              proof
                let N be num;
                assume !(n:num).
                           (N:num) <= (n:num)
                           ==> (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               ((real_of_num:num->real)(n:num))) [48];
                !(n:num).
                    (real_le:real->real->bool) (X:real)
                    ((real_of_num:num->real)(n:num))
                    ==> (!(n:num).
                             (N:num) <= (n:num)
                             ==> (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((poly:(real)list->real->real)
                                  (p:(real)list)
                                 ((real_of_num:num->real)(n:num))))
                    ==> (!(x:real).
                             (real_lt:real->real->bool) (X:real)
                             (x:real)
                             ==> (real_lt:real->real->bool)
                                 ((poly:(real)list->real->real)
                                  (p:(real)list)
                                 (x:real))
                                 ((real_of_num:num->real)0))
                    ==> (real_lt:real->real->bool)
                        ((LAST:(real)list->real) (p:(real)list))
                        ((real_of_num:num->real)0) [49]
                proof
                  let n be num;
                  assume (real_le:real->real->bool) (X:real)
                         ((real_of_num:num->real)(n:num)) [50];
                  ((N:num) <= 1 + (nmax:num->num->num) (N:num) (n:num)
                   ==> (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((poly:(real)list->real->real) (p:(real)list)
                       ((real_of_num:num->real)(1 +
                                                (nmax:num->num->num)
                                                (N:num)
                                                (n:num)))))
                  ==> (!(x:real).
                           (real_lt:real->real->bool) (X:real) (x:real)
                           ==> (real_lt:real->real->bool)
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               (x:real))
                               ((real_of_num:num->real)0))
                  ==> (real_lt:real->real->bool)
                      ((LAST:(real)list->real) (p:(real)list))
                      ((real_of_num:num->real)0) [51]
                  proof
                    assume (N:num) <=
                           1 + (nmax:num->num->num) (N:num) (n:num)
                           ==> (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               ((real_of_num:num->real)(1 +
                                                        (nmax:num->num->num)
                                                        (N:num)
                                                        (n:num)))) [52];
                    ((real_lt:real->real->bool) (X:real)
                     ((real_add:real->real->real)
                      ((real_of_num:num->real)1)
                     ((real_of_num:num->real)((nmax:num->num->num)
                                              (N:num)
                                             (n:num))))
                     ==> (real_lt:real->real->bool)
                         ((poly:(real)list->real->real) (p:(real)list)
                         ((real_add:real->real->real)
                          ((real_of_num:num->real)1)
                         ((real_of_num:num->real)((nmax:num->num->num)
                                                  (N:num)
                                                 (n:num)))))
                         ((real_of_num:num->real)0))
                    ==> (real_lt:real->real->bool)
                        ((LAST:(real)list->real) (p:(real)list))
                        ((real_of_num:num->real)0) [53]
                    proof
                      assume (real_lt:real->real->bool) (X:real)
                             ((real_add:real->real->real)
                              ((real_of_num:num->real)1)
                             ((real_of_num:num->real)((nmax:num->num->num)
                                                      (N:num)
                                                     (n:num))))
                             ==> (real_lt:real->real->bool)
                                 ((poly:(real)list->real->real)
                                  (p:(real)list)
                                 ((real_add:real->real->real)
                                  ((real_of_num:num->real)1)
                                 ((real_of_num:num->real)((nmax:num->num->num)
                                                          (N:num)
                                                         (n:num)))))
                                 ((real_of_num:num->real)0) [54];
                      (N:num) <= (n:num)
                      ==> (real_lt:real->real->bool) (X:real)
                          ((real_add:real->real->real)
                           ((real_of_num:num->real)1)
                          ((real_of_num:num->real)(n:num))) [55]
                      proof
                        assume (N:num) <= (n:num) [56];
                        (real_le:real->real->bool) (X:real)
                        ((real_of_num:num->real)(n:num))
                        ==> ((N:num) <=
                             1 + (nmax:num->num->num) (N:num) (n:num)
                             ==> (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((poly:(real)list->real->real)
                                  (p:(real)list)
                                 ((real_of_num:num->real)(1 +
                                                          (nmax:num->num->num)
                                                          (N:num)
                                                          (n:num)))))
                        ==> (N:num) <= (n:num)
                        ==> (real_lt:real->real->bool) (X:real)
                            ((real_add:real->real->real)
                             ((real_of_num:num->real)1)
                            ((real_of_num:num->real)(n:num))) [57]
                          by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),50,52,56;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EVERY_ASSUM MP_TAC),50,52,56,57;
                      ~((N:num) <= (n:num))
                      ==> (real_lt:real->real->bool) (X:real)
                          ((real_add:real->real->real)
                           ((real_of_num:num->real)1)
                          ((real_of_num:num->real)(N:num))) [58]
                      proof
                        assume ~((N:num) <= (n:num)) [59];
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)(n:num))
                        ((real_of_num:num->real)(N:num))
                        ==> (real_lt:real->real->bool) (X:real)
                            ((real_add:real->real->real)
                             ((real_of_num:num->real)1)
                            ((real_of_num:num->real)(N:num))) [60]
                        proof
                          assume (real_lt:real->real->bool)
                                 ((real_of_num:num->real)(n:num))
                                 ((real_of_num:num->real)(N:num)) [61];
                          (real_le:real->real->bool) (X:real)
                          ((real_of_num:num->real)(n:num))
                          ==> ((N:num) <=
                               1 + (nmax:num->num->num) (N:num) (n:num)
                               ==> (real_lt:real->real->bool)
                                   ((real_of_num:num->real)0)
                                   ((poly:(real)list->real->real)
                                    (p:(real)list)
                                   ((real_of_num:num->real)(1 +
                                                            (nmax:num->num->num)
                                                            (N:num)
                                                            (n:num)))))
                          ==> (real_lt:real->real->bool)
                              ((real_of_num:num->real)(n:num))
                              ((real_of_num:num->real)(N:num))
                          ==> (real_lt:real->real->bool) (X:real)
                              ((real_add:real->real->real)
                               ((real_of_num:num->real)1)
                              ((real_of_num:num->real)(N:num))) [62]
                            by MIZ3_HOL_CONTEXT [""; ""; ""] (REAL_ARITH_TAC),50,52,61;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EVERY_ASSUM MP_TAC),50,52,61,62;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [NOT_LE; GSYM REAL_LT])),50,52,59,60;
                      (real_lt:real->real->bool) (X:real)
                      ((real_add:real->real->real)
                       ((real_of_num:num->real)1)
                      ((real_of_num:num->real)(if (N:num) <= (n:num)
                                               then (n:num)
                                               else (N:num)))) [63]
                        by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),50,52,55,58;
                      (real_lt:real->real->bool) (X:real)
                      ((real_add:real->real->real)
                       ((real_of_num:num->real)1)
                      ((real_of_num:num->real)((nmax:num->num->num)
                                               (N:num)
                                              (n:num)))) [64]
                        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [nmax]),50,52,63;
                      (N:num) <=
                      1 +
                      (if (N:num) <= (n:num) then (n:num) else (N:num)) [65]
                        by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),50;
                      (N:num) <=
                      1 + (nmax:num->num->num) (N:num) (n:num) [66]
                        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [nmax]),50,65;
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((poly:(real)list->real->real) (p:(real)list)
                      ((real_of_num:num->real)(1 +
                                               (nmax:num->num->num)
                                               (N:num)
                                               (n:num))))
                      ==> (real_lt:real->real->bool)
                          ((poly:(real)list->real->real) (p:(real)list)
                          ((real_add:real->real->real)
                           ((real_of_num:num->real)1)
                          ((real_of_num:num->real)((nmax:num->num->num)
                                                   (N:num)
                                                  (n:num)))))
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((LAST:(real)list->real) (p:(real)list))
                          ((real_of_num:num->real)0) [67]
                        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "~(x < y /\\ y < x)"); GSYM REAL_OF_NUM_ADD]),50;
                      ((N:num) <=
                       1 + (nmax:num->num->num) (N:num) (n:num)
                       ==> (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((poly:(real)list->real->real)
                            (p:(real)list)
                           ((real_of_num:num->real)(1 +
                                                    (nmax:num->num->num)
                                                    (N:num)
                                                    (n:num)))))
                      ==> (real_lt:real->real->bool)
                          ((poly:(real)list->real->real) (p:(real)list)
                          ((real_add:real->real->real)
                           ((real_of_num:num->real)1)
                          ((real_of_num:num->real)((nmax:num->num->num)
                                                   (N:num)
                                                  (n:num)))))
                          ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((LAST:(real)list->real) (p:(real)list))
                          ((real_of_num:num->real)0) [68]
                        by MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC),50,66,67;
                      (real_lt:real->real->bool)
                      ((poly:(real)list->real->real) (p:(real)list)
                      ((real_add:real->real->real)
                       ((real_of_num:num->real)1)
                      ((real_of_num:num->real)((nmax:num->num->num)
                                               (N:num)
                                              (n:num)))))
                      ((real_of_num:num->real)0)
                      ==> (real_lt:real->real->bool)
                          ((LAST:(real)list->real) (p:(real)list))
                          ((real_of_num:num->real)0) [69]
                        by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),50,52,68;
                      ((real_lt:real->real->bool) (X:real)
                       ((real_add:real->real->real)
                        ((real_of_num:num->real)1)
                       ((real_of_num:num->real)((nmax:num->num->num)
                                                (N:num)
                                               (n:num))))
                       ==> (real_lt:real->real->bool)
                           ((poly:(real)list->real->real)
                            (p:(real)list)
                           ((real_add:real->real->real)
                            ((real_of_num:num->real)1)
                           ((real_of_num:num->real)((nmax:num->num->num)
                                                    (N:num)
                                                   (n:num)))))
                           ((real_of_num:num->real)0))
                      ==> (real_lt:real->real->bool)
                          ((LAST:(real)list->real) (p:(real)list))
                          ((real_of_num:num->real)0) [70]
                        by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),50,52,64,69;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM MP_TAC),50,52,54,70;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) ASSUME_TAC (ISPEC (parse_term "&1 + &(nmax N n)")))),50,52,53;
                qed
                  by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) ASSUME_TAC (ISPEC (parse_term "1 + nmax N n")))),50,51;
                (?(n:num).
                     (real_le:real->real->bool) (X:real)
                     ((real_of_num:num->real)(n:num)))
                ==> (!(n:num).
                         (N:num) <= (n:num)
                         ==> (real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             ((poly:(real)list->real->real)
                              (p:(real)list)
                             ((real_of_num:num->real)(n:num))))
                ==> (!(x:real).
                         (real_lt:real->real->bool) (X:real) (x:real)
                         ==> (real_lt:real->real->bool)
                             ((poly:(real)list->real->real)
                              (p:(real)list)
                             (x:real))
                             ((real_of_num:num->real)0))
                ==> (real_lt:real->real->bool)
                    ((LAST:(real)list->real) (p:(real)list))
                    ((real_of_num:num->real)0) [71]
                  by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),49;
                (!(n:num).
                     (N:num) <= (n:num)
                     ==> (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((poly:(real)list->real->real) (p:(real)list)
                         ((real_of_num:num->real)(n:num))))
                ==> (!(x:real).
                         (real_lt:real->real->bool) (X:real) (x:real)
                         ==> (real_lt:real->real->bool)
                             ((poly:(real)list->real->real)
                              (p:(real)list)
                             (x:real))
                             ((real_of_num:num->real)0))
                ==> (real_lt:real->real->bool)
                    ((LAST:(real)list->real) (p:(real)list))
                    ((real_of_num:num->real)0) [72]
                  by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (ISPEC (parse_term "X:real") REAL_ARCH_SIMPLE)),71;
                (!(x:real).
                     (real_lt:real->real->bool) (X:real) (x:real)
                     ==> (real_lt:real->real->bool)
                         ((poly:(real)list->real->real) (p:(real)list)
                         (x:real))
                         ((real_of_num:num->real)0))
                ==> (real_lt:real->real->bool)
                    ((LAST:(real)list->real) (p:(real)list))
                    ((real_of_num:num->real)0) [73]
                  by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (POP_ASSUM MP_TAC),16,18,21,20,27,39,48,72;
                (real_lt:real->real->bool)
                ((LAST:(real)list->real) (p:(real)list))
                ((real_of_num:num->real)0) [74]
                  by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-3" MP_TAC),16,18,21,20,27,39,48,73;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (LABEL_ALL_TAC),16,18,21,20,27,39,48,74;
              (?(N:num).
                   !(n:num).
                       (N:num) <= (n:num)
                       ==> (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((poly:(real)list->real->real)
                            (p:(real)list)
                           ((real_of_num:num->real)(n:num))))
              ==> (real_lt:real->real->bool)
                  ((LAST:(real)list->real) (p:(real)list))
                  ((real_of_num:num->real)0) [75]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),16,18,21,20,27,39,47;
              (!(c:real).
                   ?(N:num).
                       !(n:num).
                           (N:num) <= (n:num)
                           ==> (real_lt:real->real->bool) (c:real)
                               ((poly:(real)list->real->real)
                                (p:(real)list)
                               ((real_of_num:num->real)(n:num))))
              ==> (real_lt:real->real->bool)
                  ((LAST:(real)list->real) (p:(real)list))
                  ((real_of_num:num->real)0) [76]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (ISPEC (parse_term "&0")))),16,18,21,20,27,39,75;
              (mono_unbounded_above:(num->real)->bool)
              (\(n:num).
                   (poly:(real)list->real->real) (p:(real)list)
                   ((real_of_num:num->real)(n:num)))
              ==> (real_lt:real->real->bool)
                  ((LAST:(real)list->real) (p:(real)list))
                  ((real_of_num:num->real)0) [77]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [mono_unbounded_above]),16,18,21,20,27,39,76;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "mono_unbounded_above (\\n. poly p (&n))")),16,18,21,20,27,39,46,77;
            (real_lt:real->real->bool)
            ((LAST:(real)list->real) (p:(real)list))
            ((real_of_num:num->real)0) [78]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CLAIM (parse_term "mono_unbounded_above (\\n. LAST p * &n pow degree p)")),16,18,21,20,27,37,38;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),16,18,21,20,27,78;
          (real_lt:real->real->bool)
          ((LAST:(real)list->real) (p:(real)list))
          ((real_of_num:num->real)0)
          ==> (real_lt:real->real->bool)
              ((LAST:(real)list->real) (p:(real)list))
              ((real_of_num:num->real)0) [79]
          proof
            assume (real_lt:real->real->bool)
                   ((LAST:(real)list->real) (p:(real)list))
                   ((real_of_num:num->real)0) [80];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (FIRST_ASSUM MATCH_ACCEPT_TAC),16,18,21,20,80;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (POP_ASSUM DISJ_CASES_TAC),16,18,21,20,25,26,79;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (DISJ_CASES_TAC
  (ISPECL [parse_term "&0"; parse_term "LAST (p:real list)"] REAL_LT_TOTAL)),16,18,21,20,22,24;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),16,18,19;
    (normal:(real)list->bool) (p:(real)list)
    ==> (?(X:real).
             !(x:real).
                 (real_lt:real->real->bool) (X:real) (x:real)
                 ==> (real_lt:real->real->bool)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (x:real))
                     ((real_of_num:num->real)0))
    ==> (real_lt:real->real->bool)
        ((LAST:(real)list->real) (p:(real)list))
        ((real_of_num:num->real)0) [81]
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (fun x -> then_ (MP_TAC (MATCH_MP LIM_POLY2 x)) (ASSUME_TAC x))),16,17;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [AND_IMP_THM]),16,81;
qed
  by MIZ3_HOL_BRANCHES [] 2 (CASES_ON (parse_term "LENGTH p = 1")),2,15;
|miz}))]);;

(* }}} *)

let NORMALIZE_LENGTH_MONO = prove_by_refinement(
  `!l. LENGTH (normalize l) <= LENGTH l`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:892:4:NORMALIZE_LENGTH_MONO:0", {miz|!(l:(real)list).
    (LENGTH:(real)list->num)
    ((normalize:(real)list->(real)list) (l:(real)list)) <=
    (LENGTH:(real)list->num) (l:(real)list) [1]
proof
  (LENGTH:(real)list->num) ((normalize:(real)list->(real)list) []) <=
  (LENGTH:(real)list->num) [] [2] by MESON_TAC [normalize; LE_REFL];
  !(h:real) (t:(real)list).
      (LENGTH:(real)list->num)
      ((normalize:(real)list->(real)list) (t:(real)list)) <=
      (LENGTH:(real)list->num) (t:(real)list)
      ==> (LENGTH:(real)list->num)
          ((normalize:(real)list->(real)list)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) <=
          (LENGTH:(real)list->num)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) [3]
  proof
    let h be real;
    let t be (real)list;
    assume (LENGTH:(real)list->num)
           ((normalize:(real)list->(real)list) (t:(real)list)) <=
           (LENGTH:(real)list->num) (t:(real)list) [4];
    (h:real) = (real_of_num:num->real)0
    ==> (normalize:(real)list->(real)list) (t:(real)list) = []
    ==> (LENGTH:(real)list->num) [] <=
        (SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)) [5]
    proof
      assume (h:real) = (real_of_num:num->real)0 [6];
      assume (normalize:(real)list->(real)list) (t:(real)list) = [] [7];
      (LENGTH:(real)list->num)
      ((normalize:(real)list->(real)list) (t:(real)list)) <=
      (LENGTH:(real)list->num) (t:(real)list)
      ==> (normalize:(real)list->(real)list) (t:(real)list) = []
      ==> (h:real) = (real_of_num:num->real)0
      ==> 0 <= (SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),4,7,6;
      0 <= (SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EVERY_ASSUM MP_TAC),4,7,6,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LENGTH]),4,7,6,9;
    ~((h:real) = (real_of_num:num->real)0)
    ==> (normalize:(real)list->(real)list) (t:(real)list) = []
    ==> (LENGTH:(real)list->num) [(h:real)] <=
        (SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)) [10]
    proof
      assume ~((h:real) = (real_of_num:num->real)0) [11];
      assume (normalize:(real)list->(real)list) (t:(real)list) = [] [12];
      (LENGTH:(real)list->num)
      ((normalize:(real)list->(real)list) (t:(real)list)) <=
      (LENGTH:(real)list->num) (t:(real)list)
      ==> (normalize:(real)list->(real)list) (t:(real)list) = []
      ==> ~((h:real) = (real_of_num:num->real)0)
      ==> (SUC:num->num) 0 <=
          (SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)) [13]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),4,12,11;
      (SUC:num->num) 0 <=
      (SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EVERY_ASSUM MP_TAC),4,12,11,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LENGTH]),4,12,11,14;
    ~((normalize:(real)list->(real)list) (t:(real)list) = [])
    ==> (LENGTH:(real)list->num)
        ((CONS:real->(real)list->(real)list) (h:real)
        ((normalize:(real)list->(real)list) (t:(real)list))) <=
        (SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)) [15]
    proof
      assume ~((normalize:(real)list->(real)list) (t:(real)list) = []) [16];
      (LENGTH:(real)list->num)
      ((normalize:(real)list->(real)list) (t:(real)list)) <=
      (LENGTH:(real)list->num) (t:(real)list)
      ==> ~((normalize:(real)list->(real)list) (t:(real)list) = [])
      ==> (SUC:num->num)
          ((LENGTH:(real)list->num)
          ((normalize:(real)list->(real)list) (t:(real)list))) <=
          (SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)) [17]
        by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),4,16;
      (SUC:num->num)
      ((LENGTH:(real)list->num)
      ((normalize:(real)list->(real)list) (t:(real)list))) <=
      (SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)) [18]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EVERY_ASSUM MP_TAC),4,16,17;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LENGTH]),4,16,18;
    (LENGTH:(real)list->num)
    (if (normalize:(real)list->(real)list) (t:(real)list) = []
     then if (h:real) = (real_of_num:num->real)0
          then []
          else [(h:real)]
     else (CONS:real->(real)list->(real)list) (h:real)
          ((normalize:(real)list->(real)list) (t:(real)list))) <=
    (SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list)) [19]
      by MIZ3_HOL_BRANCHES [""] 3 (REPEAT COND_CASES_TAC),4,5,10,15;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LENGTH; normalize]),4,19;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}))]);;
(* }}} *)

let DEGREE_SING = prove_by_refinement(
  `!x. (degree [x] = 0)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:903:4:DEGREE_SING:0", {miz|forall x. degree [x] = 0
proof
  forall x. PRE (LENGTH (normalize [x])) = 0 [sufficient]
  proof
    let x be real;
    cases;
    suppose x = &0 [case_hyp];
    qed by (ASM_REWRITE_TAC [normalize; LENGTH] THEN ARITH_TAC), case_hyp;
    suppose ~(x = &0) [case_hyp2];
      (normalize [x] = [x]) [first] by ASM_MESON_TAC [NORMALIZE_SING], case_hyp2;
      normalize [x] = [x] ==> PRE (LENGTH (normalize [x])) = 0 [second]
      proof
        PRE (LENGTH [x]) = 0 [sufficient2] by (REWRITE_TAC [LENGTH] THEN ARITH_TAC), case_hyp2;
      qed by DISCH_THEN SUBST1_TAC, case_hyp2, sufficient2;
    qed by CLAIM (parse_term "normalize [x] = [x]"), case_hyp2, first, second;
  end;
qed by REWRITE_TAC [degree], sufficient;
|miz}))]);;
(* }}} *)

let DEGREE_CONS = prove_by_refinement(
  `!h t. normal t ==> (degree (CONS h t) = 1 + degree t)`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:920:4:DEGREE_CONS:0", {miz|!(h:real) (t:(real)list).
    (normal:(real)list->bool) (t:(real)list)
    ==> (degree:(real)list->num)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
        1 + (degree:(real)list->num) (t:(real)list) [1]
proof
  let h be real;
  let t be (real)list;
  assume (normal:(real)list->bool) (t:(real)list) [2];
  (normal:(real)list->bool)
  ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [NORMAL_CONS]),2;
  ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) = [])
  ==> (normalize:(real)list->(real)list)
      ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
      (CONS:real->(real)list->(real)list) (h:real) (t:(real)list)
  ==> (PRE:num->num)
      ((LENGTH:(real)list->num)
      ((normalize:(real)list->(real)list)
      ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))) =
      1 +
      (PRE:num->num)
      ((LENGTH:(real)list->num)
      ((normalize:(real)list->(real)list) (t:(real)list))) [4]
  proof
    assume ~((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list) =
             []) [5];
    assume (normalize:(real)list->(real)list)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list)) =
           (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) [6];
    ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) = [])
    ==> (normalize:(real)list->(real)list)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
        (CONS:real->(real)list->(real)list) (h:real) (t:(real)list)
    ==> (normalize:(real)list->(real)list) (t:(real)list) =
        (t:(real)list) /\
        ~((t:(real)list) = [])
    ==> (PRE:num->num)
        ((LENGTH:(real)list->num)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
        1 +
        (PRE:num->num)
        ((LENGTH:(real)list->num)
        ((normalize:(real)list->(real)list) (t:(real)list))) [7]
    proof
      assume ~((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list) =
               []) [8];
      assume (normalize:(real)list->(real)list)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)) =
             (CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list) [9];
      assume (normalize:(real)list->(real)list) (t:(real)list) =
             (t:(real)list) /\
             ~((t:(real)list) = []) [10];
      ~((LENGTH:(real)list->num) (t:(real)list) = 0) [11]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [LENGTH_0]),10,9,8;
      ~((LENGTH:(real)list->num) (t:(real)list) = 0)
      ==> (PRE:num->num)
          ((LENGTH:(real)list->num)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
          1 +
          (PRE:num->num)
          ((LENGTH:(real)list->num)
          ((normalize:(real)list->(real)list) (t:(real)list))) [12]
      proof
        assume ~((LENGTH:(real)list->num) (t:(real)list) = 0) [13];
        ~((LENGTH:(real)list->num) (t:(real)list) = 0)
        ==> (PRE:num->num)
            ((SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list))) =
            1 +
            (PRE:num->num) ((LENGTH:(real)list->num) (t:(real)list)) [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),10,9,8;
        (PRE:num->num)
        ((SUC:num->num) ((LENGTH:(real)list->num) (t:(real)list))) =
        1 + (PRE:num->num) ((LENGTH:(real)list->num) (t:(real)list)) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),10,9,8,13,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LENGTH]),10,9,8,13,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CLAIM (parse_term "~(LENGTH t = 0)")),10,9,8,11,12;
    (PRE:num->num)
    ((LENGTH:(real)list->num)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
    1 +
    (PRE:num->num)
    ((LENGTH:(real)list->num)
    ((normalize:(real)list->(real)list) (t:(real)list))) [16]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [normal])),2,6,5,7;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),2,6,5,16;
  (normalize:(real)list->(real)list)
  ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
  (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) /\
  ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) = [])
  ==> (PRE:num->num)
      ((LENGTH:(real)list->num)
      ((normalize:(real)list->(real)list)
      ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))) =
      1 +
      (PRE:num->num)
      ((LENGTH:(real)list->num)
      ((normalize:(real)list->(real)list) (t:(real)list))) [17]
    by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),2,4;
  (normal:(real)list->bool)
  ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
  ==> (degree:(real)list->num)
      ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
      1 + (degree:(real)list->num) (t:(real)list) [18]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [normal; degree]),2,17;
qed
  by MIZ3_HOL_BRANCHES [""] 2 (CLAIM (parse_term "normal (CONS h t)")),2,3,18;
|miz}))]);;

(* }}} *)

(* ---------------------------------------------------------------------- *)
(*  Now the derivative                                                    *)
(* ---------------------------------------------------------------------- *)

let PDA_LENGTH = prove_by_refinement(
 `!p n. ~(p = []) ==> (LENGTH(poly_diff_aux n p) = LENGTH p)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:945:4:PDA_LENGTH:0", {miz|forall p n. ~(p = []) ==> LENGTH (poly_diff_aux n p) = LENGTH p
proof
  forall n.
      ~(([] :(real)list) = ([] :(real)list))
      ==> LENGTH (poly_diff_aux n ([] :(real)list)) =
          LENGTH ([] :(real)list) [base] by REWRITE_TAC [];
  now [step]
    let h be real;
    let t be (real)list;
    assume forall n. ~(t = []) ==> LENGTH (poly_diff_aux n t) = LENGTH t [hyp];
    thus forall n.
        ~(CONS h t = [])
        ==> LENGTH (poly_diff_aux n (CONS h t)) = LENGTH (CONS h t)
    proof
      let n be num;
      LENGTH (poly_diff_aux n (CONS h t)) = LENGTH (CONS h t) [sufficient]
      proof
        SUC (LENGTH (poly_diff_aux (SUC n) t)) = SUC (LENGTH t) [sufficient2]
        proof
          cases;
          suppose (t = []) [case_hyp];
          qed by ASM_REWRITE_TAC [LENGTH; poly_diff_aux], case_hyp;
          suppose ~(t = []) [case_hyp2];
          qed by ASM_MESON_TAC [], hyp, case_hyp2;
        end;
      qed by REWRITE_TAC [LENGTH; poly_diff_aux], sufficient2;
    qed by DISCH_THEN IGNORE, hyp, sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))]);;
(* }}} *)

let POLY_DIFF_LENGTH = prove_by_refinement(
 `!p. LENGTH (poly_diff p) = PRE (LENGTH p)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:959:4:POLY_DIFF_LENGTH:0", {miz|forall p. LENGTH (poly_diff p) = PRE (LENGTH p)
proof
  LENGTH (poly_diff ([] :(real)list)) = PRE (LENGTH ([] :(real)list)) [base] by REWRITE_TAC [poly_diff; LENGTH; PRE];
  now [step]
    let h be real;
    let t be (real)list;
    assume LENGTH (poly_diff t) = PRE (LENGTH t) [hyp];
    thus LENGTH (poly_diff (CONS h t)) = PRE (LENGTH (CONS h t))
    proof
      cases;
      suppose (t = []) [case_hyp];
      qed by (ASM_REWRITE_TAC [LENGTH; PRE] THEN REWRITE_TAC [poly_diff; NOT_CONS_NIL; TL; PRE; poly_diff_aux; LENGTH]), hyp, case_hyp;
      suppose ~(t = []) [case_hyp2];
        LENGTH (poly_diff_aux 1 t) = LENGTH t [sufficient] by MATCH_MP_TAC PDA_LENGTH, case_hyp2;
      qed by REWRITE_TAC [poly_diff; TL; LENGTH; PRE; NOT_CONS_NIL], sufficient;
    end;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))]);;
(* }}} *)

let POLY_DIFF_SING = prove_by_refinement(
 `!p h. (poly_diff p = [h]) <=> ?x. p = [x; h]`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:974:4:POLY_DIFF_SING:0", {miz|!(p:(real)list) (h:real).
    ((poly_diff:(real)list->(real)list) (p:(real)list) = [(h:real)]) =
    (?(x:real). (p:(real)list) = [(x:real); (h:real)]) [1]
proof
  let p be (real)list;
  let h be real;
  (LENGTH:(real)list->num) (p:(real)list) = 0
  ==> ((poly_diff:(real)list->(real)list) (p:(real)list) = [(h:real)]) =
      (?(x:real). (p:(real)list) = [(x:real); (h:real)]) [2]
  proof
    assume (LENGTH:(real)list->num) (p:(real)list) = 0 [3];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [poly_diff; LENGTH_0; NOT_CONS_NIL]),3;
  (LENGTH:(real)list->num) (p:(real)list) = 1 \/
  (LENGTH:(real)list->num) (p:(real)list) = 2 \/
  2 < (LENGTH:(real)list->num) (p:(real)list)
  ==> ((poly_diff:(real)list->(real)list) (p:(real)list) = [(h:real)]) =
      (?(x:real). (p:(real)list) = [(x:real); (h:real)]) [4]
  proof
    assume (LENGTH:(real)list->num) (p:(real)list) = 1 \/
           (LENGTH:(real)list->num) (p:(real)list) = 2 \/
           2 < (LENGTH:(real)list->num) (p:(real)list) [5];
    (LENGTH:(real)list->num) (p:(real)list) = 1
    ==> ((poly_diff:(real)list->(real)list) (p:(real)list) =
         [(h:real)]) =
        (?(x:real). (p:(real)list) = [(x:real); (h:real)]) [6]
    proof
      assume (LENGTH:(real)list->num) (p:(real)list) = 1 [7];
      (?(x:real). (p:(real)list) = [(x:real)])
      ==> ((poly_diff:(real)list->(real)list) (p:(real)list) =
           [(h:real)]) =
          (?(x:real). (p:(real)list) = [(x:real); (h:real)]) [8]
      proof
        assume ?(x:real). (p:(real)list) = [(x:real)] [9];
        !(x:real).
            (p:(real)list) = [(x:real)]
            ==> ((poly_diff:(real)list->(real)list) (p:(real)list) =
                 [(h:real)]) =
                (?(x:real). (p:(real)list) = [(x:real); (h:real)]) [10]
        proof
          let x be real;
          assume (p:(real)list) = [(x:real)] [11];
          ~(?(x':real). [(x:real)] = [(x':real); (h:real)]) [12]
            from ASM_MESON_TAC (!LIST_REWRITES);
          ((poly_diff:(real)list->(real)list) [(x:real)] = [(h:real)]) =
          (?(x':real). [(x:real)] = [(x':real); (h:real)]) [13]
            by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [poly_diff; NOT_CONS_NIL; TL; poly_diff_aux]),12;
        qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM SUBST1_TAC),11,13;
        (?(x:real). (p:(real)list) = [(x:real)])
        ==> ((poly_diff:(real)list->(real)list) (p:(real)list) =
             [(h:real)]) =
            (?(x:real). (p:(real)list) = [(x:real); (h:real)]) [14]
          by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),10;
      qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),9,14;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [LENGTH_1])),7,8;
    (LENGTH:(real)list->num) (p:(real)list) = 2 \/
    2 < (LENGTH:(real)list->num) (p:(real)list)
    ==> ((poly_diff:(real)list->(real)list) (p:(real)list) =
         [(h:real)]) =
        (?(x:real). (p:(real)list) = [(x:real); (h:real)]) [15]
    proof
      assume (LENGTH:(real)list->num) (p:(real)list) = 2 \/
             2 < (LENGTH:(real)list->num) (p:(real)list) [16];
      (LENGTH:(real)list->num) (p:(real)list) = 2
      ==> ((poly_diff:(real)list->(real)list) (p:(real)list) =
           [(h:real)]) =
          (?(x:real). (p:(real)list) = [(x:real); (h:real)]) [17]
      proof
        assume (LENGTH:(real)list->num) (p:(real)list) = 2 [18];
        (?(h:real) (t:real). (p:(real)list) = [(h:real); (t:real)])
        ==> ((poly_diff:(real)list->(real)list) (p:(real)list) =
             [(h:real)]) =
            (?(x:real). (p:(real)list) = [(x:real); (h:real)]) [19]
        proof
          assume ?(h:real) (t:real).
                     (p:(real)list) = [(h:real); (t:real)] [20];
          !(h':real) (t:real).
              (p:(real)list) = [(h':real); (t:real)]
              ==> ((poly_diff:(real)list->(real)list) (p:(real)list) =
                   [(h:real)]) =
                  (?(x:real). (p:(real)list) = [(x:real); (h:real)]) [21]
          proof
            let h' t be real;
            assume (p:(real)list) = [(h':real); (t:real)] [22];
            ([(t:real)] = [(h:real)]) =
            (?(x:real). [(h':real); (t:real)] = [(x:real); (h:real)]) [23]
              by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [CONS_11]),22;
          qed
            by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [poly_diff; NOT_CONS_NIL; TL; poly_diff_aux; REAL_MUL_LID]),22,23;
          (?(h:real) (t:real). (p:(real)list) = [(h:real); (t:real)])
          ==> ((poly_diff:(real)list->(real)list) (p:(real)list) =
               [(h:real)]) =
              (?(x:real). (p:(real)list) = [(x:real); (h:real)]) [24]
            by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),21;
        qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),20,24;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (RULE_ASSUM_TAC (MATCH_EQ_MP LENGTH_PAIR)),18,19;
      2 < (LENGTH:(real)list->num) (p:(real)list)
      ==> ((poly_diff:(real)list->(real)list) (p:(real)list) =
           [(h:real)]) =
          (?(x:real). (p:(real)list) = [(x:real); (h:real)]) [25]
      proof
        assume 2 < (LENGTH:(real)list->num) (p:(real)list) [26];
        (poly_diff:(real)list->(real)list) (p:(real)list) = [(h:real)]
        ==> (?(x:real). (p:(real)list) = [(x:real); (h:real)]) [27]
        proof
          assume (poly_diff:(real)list->(real)list) (p:(real)list) =
                 [(h:real)] [28];
          (LENGTH:(real)list->num)
          ((poly_diff:(real)list->(real)list) (p:(real)list)) =
          (LENGTH:(real)list->num) [(h:real)]
          ==> (?(x:real). (p:(real)list) = [(x:real); (h:real)]) [29]
          proof
            assume (LENGTH:(real)list->num)
                   ((poly_diff:(real)list->(real)list) (p:(real)list)) =
                   (LENGTH:(real)list->num) [(h:real)] [30];
            (LENGTH:(real)list->num)
            ((poly_diff:(real)list->(real)list) (p:(real)list)) =
            (SUC:num->num) 0
            ==> (?(x:real). (p:(real)list) = [(x:real); (h:real)]) [31]
            proof
              assume (LENGTH:(real)list->num)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list)) =
                     (SUC:num->num) 0 [32];
              (PRE:num->num) ((LENGTH:(real)list->num) (p:(real)list)) =
              1 [33]
                by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [POLY_DIFF_LENGTH; ARITH_RULE (parse_term "SUC 0 = 1")]),26,32;
              (PRE:num->num) ((LENGTH:(real)list->num) (p:(real)list)) =
              1
              ==> (?(x:real). (p:(real)list) = [(x:real); (h:real)]) [34]
              proof
                assume (PRE:num->num)
                       ((LENGTH:(real)list->num) (p:(real)list)) =
                       1 [35];
                (PRE:num->num)
                ((LENGTH:(real)list->num) (p:(real)list)) =
                1
                ==> (LENGTH:(real)list->num) (p:(real)list) = 2 [36]
                  by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),26,32;
                (LENGTH:(real)list->num) (p:(real)list) = 2 [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM MP_TAC),26,32,35,36;
                (LENGTH:(real)list->num) (p:(real)list) = 2
                ==> (?(x:real). (p:(real)list) = [(x:real); (h:real)]) [38]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [LT_REFL]),26,32,35;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CLAIM (parse_term "LENGTH p = 2")),26,32,35,37,38;
            qed
              by MIZ3_HOL_BRANCHES [""; ""] 2 (CLAIM (parse_term "PRE (LENGTH p) = 1")),26,32,33,34;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [LENGTH])),26,30,31;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM
  ((o) ASSUME_TAC (AP_TERM (parse_term "LENGTH:((real) list) -> num")))),26,28,29;
        !(x:real).
            (p:(real)list) = [(x:real); (h:real)]
            ==> (poly_diff:(real)list->(real)list) (p:(real)list) =
                [(h:real)] [39]
        proof
          let x be real;
          assume (p:(real)list) = [(x:real); (h:real)] [40];
          (poly_diff:(real)list->(real)list) [(x:real); (h:real)] =
          [(h:real)] [41]
            by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [poly_diff; NOT_CONS_NIL; TL; poly_diff_aux; REAL_MUL_LID]),26,40;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),26,40,41;
        (?(x:real). (p:(real)list) = [(x:real); (h:real)])
        ==> (poly_diff:(real)list->(real)list) (p:(real)list) =
            [(h:real)] [42]
          by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),26,39;
      qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),26,27,42;
    qed by MIZ3_HOL_BRANCHES [""] 2 (POP_ASSUM DISJ_CASES_TAC),16,17,25;
  qed by MIZ3_HOL_BRANCHES [""] 2 (POP_ASSUM DISJ_CASES_TAC),5,6,15;
qed
  by MIZ3_HOL_BRANCHES [] 2 (DISJ_CASES_TAC
  (ISPEC (parse_term "LENGTH (p:real list)")
     (ARITH_RULE (parse_term "!n. (n = 0) \\/ (n = 1) \\/ (n = 2) \\/ 2 < n")))),2,4;
|miz}))]);;
(* }}} *)

let lem = prove_by_refinement(
  `!p n. ~(p = []) ==> (LAST (poly_diff_aux n p) = LAST p * &(PRE(LENGTH p) + n))`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1007:4:lem:0", {miz|!(p:(real)list) (n:num).
    ~((p:(real)list) = [])
    ==> (LAST:(real)list->real)
        ((poly_diff_aux:num->(real)list->(real)list) (n:num)
        (p:(real)list)) =
        (real_mul:real->real->real)
        ((LAST:(real)list->real) (p:(real)list))
        ((real_of_num:num->real)((PRE:num->num)
                                 ((LENGTH:(real)list->num)
                                 (p:(real)list)) +
                                 (n:num))) [1]
proof
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
        (NIL :(real)list))))
     ((((=) :real->real->bool)
       ((LAST :(real)list->real)
        (((poly_diff_aux :num->(real)list->(real)list) (n :num))
         (NIL :(real)list))))
      (((real_mul :real->real->real)
        ((LAST :(real)list->real) (NIL :(real)list)))
       ((real_of_num :num->real)
        ((((+) :num->num->num)
          ((PRE :num->num)
           ((LENGTH :(real)list->num) (NIL :(real)list)))) (n :num)))))))) [2]
    by REWRITE_TAC [];
  !(h:real) (t:(real)list).
      (!(n:num).
           ~((t:(real)list) = [])
           ==> (LAST:(real)list->real)
               ((poly_diff_aux:num->(real)list->(real)list) (n:num)
               (t:(real)list)) =
               (real_mul:real->real->real)
               ((LAST:(real)list->real) (t:(real)list))
               ((real_of_num:num->real)((PRE:num->num)
                                        ((LENGTH:(real)list->num)
                                        (t:(real)list)) +
                                        (n:num))))
      ==> (!(n:num).
               ~((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list) =
                 [])
               ==> (LAST:(real)list->real)
                   ((poly_diff_aux:num->(real)list->(real)list) (n:num)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list))) =
                   (real_mul:real->real->real)
                   ((LAST:(real)list->real)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)))
                   ((real_of_num:num->real)((PRE:num->num)
                                            ((LENGTH:(real)list->num)
                                            ((CONS:real->(real)list->(real)list)
                                             (h:real)
                                            (t:(real)list))) +
                                            (n:num)))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume !(n:num).
               ~((t:(real)list) = [])
               ==> (LAST:(real)list->real)
                   ((poly_diff_aux:num->(real)list->(real)list) (n:num)
                   (t:(real)list)) =
                   (real_mul:real->real->real)
                   ((LAST:(real)list->real) (t:(real)list))
                   ((real_of_num:num->real)((PRE:num->num)
                                            ((LENGTH:(real)list->num)
                                            (t:(real)list)) +
                                            (n:num))) [4];
    !(n:num).
        ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
          [])
        ==> (LAST:(real)list->real)
            ((poly_diff_aux:num->(real)list->(real)list) (n:num)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list))) =
            (real_mul:real->real->real)
            ((LAST:(real)list->real)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list)))
            ((real_of_num:num->real)((PRE:num->num)
                                     ((LENGTH:(real)list->num)
                                     ((CONS:real->(real)list->(real)list)
                                      (h:real)
                                     (t:(real)list))) +
                                     (n:num))) [5]
    proof
      let n be num;
      assume ~((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list) =
               []) [6];
      (t:(real)list) = []
      ==> (LAST:(real)list->real)
          ((CONS:real->(real)list->(real)list)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
           (h:real))
          ((poly_diff_aux:num->(real)list->(real)list)
           ((SUC:num->num) (n:num))
          (t:(real)list))) =
          (real_mul:real->real->real)
          ((LAST:(real)list->real)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
          ((real_of_num:num->real)((PRE:num->num)
                                   ((SUC:num->num)
                                   ((LENGTH:(real)list->num)
                                   (t:(real)list))) +
                                   (n:num))) [7]
      proof
        assume (t:(real)list) = [] [8];
        (SUC:num->num) 0 - 1 + (n:num) = (n:num) [9]
          by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),4,8;
        (real_mul:real->real->real) ((real_of_num:num->real)(n:num))
        (h:real) =
        (real_mul:real->real->real) (h:real)
        ((real_add:real->real->real) ((real_of_num:num->real)0)
        ((real_of_num:num->real)(n:num))) [10]
          by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),4,8;
        (real_mul:real->real->real) ((real_of_num:num->real)(n:num))
        (h:real) =
        (real_mul:real->real->real) (h:real)
        ((real_add:real->real->real)
         ((real_of_num:num->real)((PRE:num->num) ((SUC:num->num) 0)))
        ((real_of_num:num->real)(n:num))) [11]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [PRE]),4,8,10;
        (SUC:num->num) 0 - 1 + (n:num) = (n:num)
        ==> (real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
            (h:real) =
            (real_mul:real->real->real) (h:real)
            ((real_add:real->real->real)
             ((real_of_num:num->real)((PRE:num->num)
                                     ((SUC:num->num) 0)))
            ((real_of_num:num->real)(n:num))) [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN SUBST1_TAC),4,8,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [poly_diff_aux; LAST; LENGTH; GSYM REAL_OF_NUM_ADD]),4,8,11;
      ~((t:(real)list) = [])
      ==> (LAST:(real)list->real)
          ((CONS:real->(real)list->(real)list)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
           (h:real))
          ((poly_diff_aux:num->(real)list->(real)list)
           ((SUC:num->num) (n:num))
          (t:(real)list))) =
          (real_mul:real->real->real)
          ((LAST:(real)list->real)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
          ((real_of_num:num->real)((PRE:num->num)
                                   ((SUC:num->num)
                                   ((LENGTH:(real)list->num)
                                   (t:(real)list))) +
                                   (n:num))) [13]
      proof
        assume ~((t:(real)list) = []) [14];
        (!(n:num).
             (LAST:(real)list->real)
             ((poly_diff_aux:num->(real)list->(real)list) (n:num)
             (t:(real)list)) =
             (real_mul:real->real->real)
             ((LAST:(real)list->real) (t:(real)list))
             ((real_of_num:num->real)((PRE:num->num)
                                      ((LENGTH:(real)list->num)
                                      (t:(real)list)) +
                                      (n:num))))
        ==> (LAST:(real)list->real)
            ((CONS:real->(real)list->(real)list)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(n:num))
             (h:real))
            ((poly_diff_aux:num->(real)list->(real)list)
             ((SUC:num->num) (n:num))
            (t:(real)list))) =
            (real_mul:real->real->real)
            ((LAST:(real)list->real)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list)))
            ((real_of_num:num->real)((PRE:num->num)
                                     ((SUC:num->num)
                                     ((LENGTH:(real)list->num)
                                     (t:(real)list))) +
                                     (n:num))) [15]
        proof
          assume !(n:num).
                     (LAST:(real)list->real)
                     ((poly_diff_aux:num->(real)list->(real)list)
                      (n:num)
                     (t:(real)list)) =
                     (real_mul:real->real->real)
                     ((LAST:(real)list->real) (t:(real)list))
                     ((real_of_num:num->real)((PRE:num->num)
                                              ((LENGTH:(real)list->num)
                                              (t:(real)list)) +
                                              (n:num))) [16];
          (poly_diff_aux:num->(real)list->(real)list)
          ((SUC:num->num) (n:num))
          (t:(real)list) =
          []
          ==> (real_mul:real->real->real)
              ((real_of_num:num->real)(n:num))
              (h:real) =
              (real_mul:real->real->real)
              ((LAST:(real)list->real) (t:(real)list))
              ((real_of_num:num->real)((PRE:num->num)
                                       ((SUC:num->num)
                                       ((LENGTH:(real)list->num)
                                       (t:(real)list))) +
                                       (n:num))) [17]
          proof
            assume (poly_diff_aux:num->(real)list->(real)list)
                   ((SUC:num->num) (n:num))
                   (t:(real)list) =
                   [] [18];
            (real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
            (h:real) =
            (real_mul:real->real->real)
            ((LAST:(real)list->real) (t:(real)list))
            ((real_of_num:num->real)((LENGTH:(real)list->num)
                                     (t:(real)list) +
                                     (n:num))) [19]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [PDA_LENGTH; LENGTH; LENGTH_0]),4,14,16,18;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [PRE]),4,14,16,18,19;
          ~((poly_diff_aux:num->(real)list->(real)list)
            ((SUC:num->num) (n:num))
            (t:(real)list) =
            [])
          ==> (real_mul:real->real->real)
              ((LAST:(real)list->real) (t:(real)list))
              ((real_of_num:num->real)((PRE:num->num)
                                       ((LENGTH:(real)list->num)
                                       (t:(real)list)) +
                                       (SUC:num->num) (n:num))) =
              (real_mul:real->real->real)
              ((LAST:(real)list->real) (t:(real)list))
              ((real_of_num:num->real)((PRE:num->num)
                                       ((SUC:num->num)
                                       ((LENGTH:(real)list->num)
                                       (t:(real)list))) +
                                       (n:num))) [20]
          proof
            assume ~((poly_diff_aux:num->(real)list->(real)list)
                     ((SUC:num->num) (n:num))
                     (t:(real)list) =
                     []) [21];
            ~((LENGTH:(real)list->num) (t:(real)list) = 0) [22]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LENGTH_0]),4,14,16,21;
            ~((LENGTH:(real)list->num) (t:(real)list) = 0)
            ==> (PRE:num->num)
                ((LENGTH:(real)list->num) (t:(real)list)) +
                (SUC:num->num) (n:num) =
                (LENGTH:(real)list->num) (t:(real)list) + (n:num) [23]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ARITH_TAC),4,14,16,21;
            (PRE:num->num) ((LENGTH:(real)list->num) (t:(real)list)) +
            (SUC:num->num) (n:num) =
            (LENGTH:(real)list->num) (t:(real)list) + (n:num) [24]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CLAIM (parse_term "~(LENGTH t = 0)")),4,14,16,21,22,23;
            (real_of_num:num->real)((PRE:num->num)
                                    ((LENGTH:(real)list->num)
                                    (t:(real)list)) +
                                    (SUC:num->num) (n:num)) =
            (real_of_num:num->real)((LENGTH:(real)list->num)
                                    (t:(real)list) +
                                    (n:num)) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),4,14,16,21,24;
            (LAST:(real)list->real) (t:(real)list) =
            (real_of_num:num->real)0 \/
            (real_of_num:num->real)((PRE:num->num)
                                    ((LENGTH:(real)list->num)
                                    (t:(real)list)) +
                                    (SUC:num->num) (n:num)) =
            (real_of_num:num->real)((LENGTH:(real)list->num)
                                    (t:(real)list) +
                                    (n:num)) [26]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISJ2_TAC),4,14,16,21,25;
            (real_mul:real->real->real)
            ((LAST:(real)list->real) (t:(real)list))
            ((real_of_num:num->real)((PRE:num->num)
                                     ((LENGTH:(real)list->num)
                                     (t:(real)list)) +
                                     (SUC:num->num) (n:num))) =
            (real_mul:real->real->real)
            ((LAST:(real)list->real) (t:(real)list))
            ((real_of_num:num->real)((LENGTH:(real)list->num)
                                     (t:(real)list) +
                                     (n:num))) [27]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_EQ_MP_TAC (GSYM REAL_EQ_MUL_LCANCEL)),4,14,16,21,26;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [PRE]),4,14,16,21,27;
          (if (poly_diff_aux:num->(real)list->(real)list)
              ((SUC:num->num) (n:num))
              (t:(real)list) =
              []
           then (real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
                (h:real)
           else (real_mul:real->real->real)
                ((LAST:(real)list->real) (t:(real)list))
                ((real_of_num:num->real)((PRE:num->num)
                                         ((LENGTH:(real)list->num)
                                         (t:(real)list)) +
                                         (SUC:num->num) (n:num)))) =
          (real_mul:real->real->real)
          ((LAST:(real)list->real) (t:(real)list))
          ((real_of_num:num->real)((PRE:num->num)
                                   ((SUC:num->num)
                                   ((LENGTH:(real)list->num)
                                   (t:(real)list))) +
                                   (n:num))) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),4,14,16,17,20;
          (if (poly_diff_aux:num->(real)list->(real)list)
              ((SUC:num->num) (n:num))
              (t:(real)list) =
              []
           then (real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
                (h:real)
           else (LAST:(real)list->real)
                ((poly_diff_aux:num->(real)list->(real)list)
                 ((SUC:num->num) (n:num))
                (t:(real)list))) =
          (real_mul:real->real->real)
          (if (t:(real)list) = []
           then (h:real)
           else (LAST:(real)list->real) (t:(real)list))
          ((real_of_num:num->real)((PRE:num->num)
                                   ((SUC:num->num)
                                   ((LENGTH:(real)list->num)
                                   (t:(real)list))) +
                                   (n:num))) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,14,16,28;
          (LAST:(real)list->real)
          ((CONS:real->(real)list->(real)list)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
           (h:real))
          ((poly_diff_aux:num->(real)list->(real)list)
           ((SUC:num->num) (n:num))
          (t:(real)list))) =
          (real_mul:real->real->real)
          ((LAST:(real)list->real)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
          ((real_of_num:num->real)((PRE:num->num)
                                   ((SUC:num->num)
                                   ((LENGTH:(real)list->num)
                                   (t:(real)list))) +
                                   (n:num))) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (LIST_SIMP_TAC),4,14,16,29;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,14,16,30;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM
  (fun x ->
     then_ (FIRST_ASSUM (fun y -> MP_TAC (MATCH_MP y x))) (ASSUME_TAC x))),4,14,15;
      (LAST:(real)list->real)
      ((CONS:real->(real)list->(real)list)
       ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
       (h:real))
      ((poly_diff_aux:num->(real)list->(real)list)
       ((SUC:num->num) (n:num))
      (t:(real)list))) =
      (real_mul:real->real->real)
      ((LAST:(real)list->real)
      ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
      ((real_of_num:num->real)((PRE:num->num)
                               ((SUC:num->num)
                               ((LENGTH:(real)list->num)
                               (t:(real)list))) +
                               (n:num))) [31]
        by MIZ3_HOL_BRANCHES [""] 2 (CASES_ON (parse_term "t = []")),4,7,13;
      (LAST:(real)list->real)
      ((poly_diff_aux:num->(real)list->(real)list) (n:num)
      ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
      (real_mul:real->real->real)
      ((LAST:(real)list->real)
      ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
      ((real_of_num:num->real)((PRE:num->num)
                               ((LENGTH:(real)list->num)
                               ((CONS:real->(real)list->(real)list)
                                (h:real)
                               (t:(real)list))) +
                               (n:num))) [32]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LENGTH; poly_diff_aux]),4,31;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM IGNORE),4,6,32;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}))]);;

(* }}} *)

let NONCONSTANT_LENGTH = prove_by_refinement(
  `!p. nonconstant p ==> 1 < LENGTH p`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1043:4:NONCONSTANT_LENGTH:0", {miz|forall p. nonconstant p ==> 1 < LENGTH p
proof
  forall p.
      (normalize p = p /\ ~(p = [])) /\ (forall x. ~(p = [x]))
      ==> 1 < LENGTH p [sufficient] by ASM_MESON_TAC
    [LENGTH_0;
    LENGTH_1;
    ARITH_RULE (parse_term "(x = 0) \\/ (x = 1) \\/ 1 < x")];
qed by REWRITE_TAC [nonconstant; normal], sufficient;
|miz}))]);;

(* }}} *)

let NONCONSTANT_DIFF_NIL = prove_by_refinement(
  `!p. nonconstant p ==> ~(poly_diff p = [])`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1054:4:NONCONSTANT_DIFF_NIL:0", {miz|!(p:(real)list).
    (nonconstant:(real)list->bool) (p:(real)list)
    ==> ~((poly_diff:(real)list->(real)list) (p:(real)list) = []) [1]
proof
  !(p:(real)list).
      (poly_diff:(real)list->(real)list) (p:(real)list) = []
      ==> (nonconstant:(real)list->bool) (p:(real)list)
      ==> (F:bool) [2]
  proof
    let p be (real)list;
    assume (poly_diff:(real)list->(real)list) (p:(real)list) = [] [3];
    assume (nonconstant:(real)list->bool) (p:(real)list) [4];
    1 < (LENGTH:(real)list->num) (p:(real)list) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [NONCONSTANT_LENGTH]),4,3;
    1 < (LENGTH:(real)list->num) (p:(real)list) ==> (F:bool) [6]
    proof
      assume 1 < (LENGTH:(real)list->num) (p:(real)list) [7];
      1 < (LENGTH:(real)list->num) (p:(real)list)
      ==> 0 < (PRE:num->num) ((LENGTH:(real)list->num) (p:(real)list)) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (ARITH_TAC),4,3;
      0 < (PRE:num->num) ((LENGTH:(real)list->num) (p:(real)list)) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM MP_TAC),4,3,7,8;
      0 <
      (LENGTH:(real)list->num)
      ((poly_diff:(real)list->(real)list) (p:(real)list)) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [POLY_DIFF_LENGTH]),4,3,7,9;
      ~(0 < 0) [11] by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),4,3,7;
      0 <
      (LENGTH:(real)list->num)
      ((poly_diff:(real)list->(real)list) (p:(real)list))
      ==> (F:bool) [12]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [LENGTH]),4,3,7,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CLAIM (parse_term "0 < LENGTH (poly_diff p)")),4,3,7,10,12;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (CLAIM (parse_term "1 < LENGTH p")),4,3,5,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}))]);;
(* }}} *)

let NONCONSTANT_DEGREE = prove_by_refinement(
  `!p. nonconstant p ==> 0 < degree p`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1070:4:NONCONSTANT_DEGREE:0", {miz|forall p. nonconstant p ==> 0 < degree p
proof
  let p be (real)list;
  now [sufficient]
    assume nonconstant p [hyp];
    thus nonconstant p ==> 0 < degree p
    proof
      normal p /\ (forall x. ~(p = [x])) ==> 0 < PRE (LENGTH (normalize p)) [sufficient2]
      proof
        assume normal p /\ (forall x. ~(p = [x])) [hyp2];
        normal p [part] by MESON_TAC, hyp2;
        forall x. ~(p = [x]) [part2] by MESON_TAC, hyp2;
        normalize p = p [first] by ASM_MESON_TAC [normal], hyp, part, part2;
        normalize p = p ==> 0 < PRE (LENGTH (normalize p)) [second]
        proof
          assume normalize p = p [hyp3];
          0 < PRE (LENGTH p) [sufficient3]
          proof
            1 < LENGTH p [first2] by ASM_MESON_TAC [NONCONSTANT_LENGTH], hyp, part, part2, hyp3;
            1 < LENGTH p ==> 0 < PRE (LENGTH p) [second2] by ARITH_TAC, hyp, part, part2, hyp3;
          qed by CLAIM (parse_term "1 < LENGTH p"), hyp, part, part2, hyp3, first2, second2;
        qed by ASM_REWRITE_TAC [], hyp, part, part2, hyp3, sufficient3;
      qed by CLAIM (parse_term "normalize p = p"), hyp, part, part2, first, second;
    qed by REWRITE_TAC [nonconstant; degree], sufficient2;
  end;
qed by DISCH_THEN (fun x -> then_ (ASSUME_TAC x) (MP_TAC x)), sufficient;
|miz}))]);;
(* }}} *)

let POLY_DIFF_LAST_LEM = prove_by_refinement(
  `!p. nonconstant p ==> (LAST (poly_diff p) = LAST p * &(degree p))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1088:4:POLY_DIFF_LAST_LEM:0", {miz|forall p. nonconstant p ==> LAST (poly_diff p) = LAST p * &(degree p)
proof
  forall p.
      normal p /\ (forall x. ~(p = [x]))
      ==> LAST (if p = [] then [] else poly_diff_aux 1 (TL p)) =
          LAST p * &(degree p) [sufficient]
  proof
    let p be (real)list;
    assume normal p /\ (forall x. ~(p = [x])) [hyp];
    normal p [part] by MESON_TAC, hyp;
    forall x. ~(p = [x]) [part2] by MESON_TAC, hyp;
    now [first]
      assume (p = []) [hyp2];
      thus LAST [] = LAST p * &(degree p) by ASM_MESON_TAC [normal], part, part2, hyp2;
    end;
    now [second]
      assume ~(p = []) [hyp3];
      thus LAST (poly_diff_aux 1 (TL p)) = LAST p * &(degree p)
      proof
        ~(TL p = []) [first2] by ASM_MESON_TAC [TL; NOT_CONS_NIL; list_CASES; TL_NIL], part, part2, hyp3;
        ~(TL p = []) ==> LAST (poly_diff_aux 1 (TL p)) = LAST p * &(degree p) [second2]
        proof
          now [sufficient2]
            assume ~(TL p = []) [hyp4];
            thus (forall n.
                 LAST (poly_diff_aux n (TL p)) =
                 LAST (TL p) * &(PRE (LENGTH (TL p)) + n))
            ==> LAST (poly_diff_aux 1 (TL p)) = LAST p * &(degree p)
            proof
              now [sufficient3]
                assume LAST (poly_diff_aux 1 (TL p)) =
                LAST (TL p) * &(PRE (LENGTH (TL p)) + 1) [hyp5];
                thus LAST (poly_diff_aux 1 (TL p)) = LAST p * &(degree p)
                proof
                  LAST (TL p) * &(PRE (LENGTH (TL p)) + 1) = LAST p * &(degree p) [sufficient4]
                  proof
                    LAST (TL p) = LAST p [first3] by ASM_MESON_TAC [LAST_TL], part, part2, hyp3, hyp4, hyp5;
                    LAST (TL p) = LAST p
                    ==> LAST (TL p) * &(PRE (LENGTH (TL p)) + 1) = LAST p * &(degree p) [second3]
                    proof
                      LAST p * &(PRE (LENGTH (TL p)) + 1) = LAST p * &(degree p) [sufficient5]
                      proof
                        LAST p * &(PRE (LENGTH (TL p)) + 1) =
                        LAST p * &(PRE (LENGTH (normalize p))) [sufficient6]
                        proof
                          normalize p = p [first4] by ASM_MESON_TAC [normal], part, part2, hyp3, hyp4, hyp5;
                          normalize p = p
                          ==> LAST p * &(PRE (LENGTH (TL p)) + 1) =
                              LAST p * &(PRE (LENGTH (normalize p))) [second4]
                          proof
                            LAST p * &(PRE (LENGTH (TL p)) + 1) = LAST p * &(PRE (LENGTH p)) [sufficient7]
                            proof
                              LAST p = &0 \/ &(PRE (LENGTH (TL p)) + 1) = &(PRE (LENGTH p)) [sufficient8]
                              proof
                                &(PRE (LENGTH (TL p)) + 1) = &(PRE (LENGTH p)) [sufficient9]
                                proof
                                  PRE (LENGTH (TL p)) + 1 = PRE (LENGTH p) [sufficient10]
                                  proof
                                    PRE (PRE (LENGTH p)) + 1 = PRE (LENGTH p) [sufficient11]
                                    proof
                                      ~(LENGTH p = 0) [first5] by ASM_MESON_TAC [LENGTH_0], part, part2, hyp3, hyp4, hyp5;
                                      ~(LENGTH p = 0) ==> PRE (PRE (LENGTH p)) + 1 = PRE (LENGTH p) [second5]
                                      proof
                                        ~(LENGTH p = 1) [first6] by ASM_MESON_TAC [LENGTH_1], part, part2, hyp3, hyp4, hyp5;
                                        ~(LENGTH p = 1)
                                        ==> ~(LENGTH p = 0)
                                        ==> PRE (PRE (LENGTH p)) + 1 = PRE (LENGTH p) [second6] by ARITH_TAC, part, part2, hyp3, hyp4, hyp5;
                                      qed by CLAIM (parse_term "~(LENGTH p = 1)"), part, part2, hyp3, hyp4, hyp5, first6, second6;
                                    qed by CLAIM (parse_term "~(LENGTH p = 0)"), part, part2, hyp3, hyp4, hyp5, first5, second5;
                                  qed by ASM_SIMP_TAC
                                    [Miz3_import_facts.get "@binding:Rqe/rqe_list.ml:289:4:LENGTH_TL:0"], part, part2, hyp3, hyp4, hyp5, sufficient11;
                                qed by AP_TERM_TAC, sufficient10;
                              qed by DISJ2_TAC, part, part2, hyp3, hyp4, hyp5, sufficient9;
                            qed by MATCH_EQ_MP_TAC (GSYM REAL_EQ_MUL_LCANCEL), part, part2, hyp3, hyp4, hyp5, sufficient8;
                          qed by DISCH_THEN SUBST1_TAC, part, part2, hyp3, hyp4, hyp5, sufficient7;
                        qed by CLAIM (parse_term "normalize p = p"), part, part2, hyp3, hyp4, hyp5, first4, second4;
                      qed by REWRITE_TAC [degree], sufficient6;
                    qed by DISCH_THEN SUBST1_TAC, part, part2, hyp3, hyp4, hyp5, sufficient5;
                  qed by CLAIM (parse_term "LAST (TL p) = LAST p"), part, part2, hyp3, hyp4, hyp5, first3, second3;
                qed by ASM_REWRITE_TAC [], part, part2, hyp3, hyp4, hyp5, sufficient4;
              end;
            qed by DISCH_THEN ((o) ASSUME_TAC (ISPEC (parse_term "1"))), part, part2, hyp3, hyp4, sufficient3;
          end;
        qed by DISCH_THEN
          (fun x ->
             then_
               (MP_TAC
                  (MATCH_MP
                     (Miz3_import_facts.get "@binding:Rqe/asym.ml:1007:4:lem:0") x))
               (ASSUME_TAC x)), part, part2, hyp3, sufficient2;
      qed by CLAIM (parse_term "~(TL p = [])"), part, part2, hyp3, first2, second2;
    end;
  qed by COND_CASES_TAC, part, part2, first, second;
qed by REWRITE_TAC [nonconstant; poly_diff], sufficient;
|miz}))]);;
(* }}} *)

let NONCONSTANT_DIFF_0 = prove_by_refinement(
  `!p. nonconstant p ==> ~(poly_diff p = [&0])`,
(* {{{ Proof *)

[
  STRIP_TAC;
  DISCH_THEN (fun x -> MP_TAC x THEN ASSUME_TAC x);
  REWRITE_TAC[nonconstant];
  REPEAT STRIP_TAC;
  CLAIM `~(p = [])`;
  ASM_MESON_TAC[normal];
  DISCH_THEN (fun x -> RULE_ASSUM_TAC (REWRITE_RULE[x]) THEN ASSUME_TAC x);
  CLAIM `~(LAST p = &0)`;
  MATCH_MP_TAC NORMAL_LAST_NONZERO;
  FIRST_ASSUM MATCH_ACCEPT_TAC;
  STRIP_TAC;
  CLAIM `LAST p * &(degree p) = &0`;
  ASM_SIMP_TAC[GSYM POLY_DIFF_LAST_LEM];
  REWRITE_TAC[LAST];
  STRIP_TAC;
  CLAIM `(LAST p = &0) \/ (&(degree p) = &0)`;
  ASM_MESON_TAC[REAL_ENTIRE];
  STRIP_TAC;
  ASM_MESON_TAC[];
  CLAIM `?h t. p = CONS h t`;
  ASM_MESON_TAC[list_CASES];
  STRIP_TAC;
  CLAIM `normal t`;
  ASM_MESON_TAC[NORMAL_TAIL];
  STRIP_TAC;
  FIRST_ASSUM (MP_TAC o (MATCH_MP (ISPECL [`h:real`;`t:real list`] DEGREE_CONS)));
  STRIP_TAC;
  CLAIM `degree p = 0`;
  ASM_MESON_TAC [REAL_OF_NUM_EQ];
  ASM_REWRITE_TAC[];
  ARITH_TAC;
]);;

(* }}} *)

let POLY_DIFF_LAST_LT = prove_by_refinement(
 `!p. nonconstant p ==> (LAST (poly_diff p) < &0 <=> LAST p < &0)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1160:4:POLY_DIFF_LAST_LT:0", {miz|forall p. nonconstant p ==> (LAST (poly_diff p) < &0 <=> LAST p < &0)
proof
  let p be (real)list;
  assume nonconstant p [hyp];
  LAST p * &(degree p) < &0 <=> LAST p < &0 [sufficient]
  proof
    &0 <= &(degree p) [first] by REAL_ARITH_TAC, hyp;
    &0 <= &(degree p) ==> (LAST p * &(degree p) < &0 <=> LAST p < &0) [second]
    proof
      assume &0 <= &(degree p) [hyp2];
      LAST p * &(degree p) < &0 ==> LAST p < &0 [forward] by ASM_MESON_TAC ([REAL_MUL_LT] @ (!REAL_REWRITES)), hyp, hyp2;
      now [backward]
        assume LAST p < &0 [hyp3];
        thus LAST p * &(degree p) < &0
        proof
          0 < degree p [first2] by ASM_MESON_TAC [NONCONSTANT_DEGREE], hyp, hyp2, hyp3;
          0 < degree p ==> LAST p * &(degree p) < &0 [second2]
          proof
            assume 0 < degree p [hyp4];
            &0 < &(degree p) [first3] by (REAL_SIMP_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC), hyp, hyp2, hyp3, hyp4;
            &0 < &(degree p) ==> LAST p * &(degree p) < &0 [second3]
            proof
              assume &0 < &(degree p) [hyp5];
            qed by (MATCH_EQ_MP_TAC (GSYM REAL_MUL_LT) THEN ASM_REWRITE_TAC []), hyp, hyp2, hyp3, hyp4, hyp5;
          qed by CLAIM (parse_term "&0 < &(degree p)"), hyp, hyp2, hyp3, hyp4, first3, second3;
        qed by CLAIM (parse_term "0 < degree p"), hyp, hyp2, hyp3, first2, second2;
      end;
    qed by EQ_TAC, forward, backward;
  qed by CLAIM (parse_term "&0 <= &(degree p)"), hyp, first, second;
qed by ASM_SIMP_TAC [POLY_DIFF_LAST_LEM], hyp, sufficient;
|miz}))]);;
(* }}} *)

let POLY_DIFF_LAST_GT = prove_by_refinement(
 `!p. nonconstant p ==> (&0 < LAST (poly_diff p) <=> &0 < LAST p)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1184:4:POLY_DIFF_LAST_GT:0", {miz|forall p. nonconstant p ==> (&0 < LAST (poly_diff p) <=> &0 < LAST p)
proof
  let p be (real)list;
  assume nonconstant p [hyp];
  &0 < LAST p * &(degree p) <=> &0 < LAST p [sufficient]
  proof
    &0 < &(degree p) [first] by ASM_MESON_TAC [NONCONSTANT_DEGREE; REAL_OF_NUM_LT], hyp;
    &0 < &(degree p) ==> (&0 < LAST p * &(degree p) <=> &0 < LAST p) [second]
    proof
      assume &0 < &(degree p) [hyp2];
      &0 < LAST p * &(degree p) ==> &0 < LAST p [forward]
      proof
        LAST p < &0 /\ &(degree p) < &0 \/ &0 < LAST p /\ &0 < &(degree p)
        ==> &0 < LAST p [sufficient2]
        proof
          now [sufficient3]
            assume LAST p < &0 [hyp3];
            assume &(degree p) < &0 [hyp4];
            thus &0 < LAST p by (EVERY_ASSUM MP_TAC THEN REAL_ARITH_TAC), hyp, hyp2, hyp3, hyp4;
          end;
        qed by STRIP_TAC, hyp, hyp2, sufficient3;
      qed by REWRITE_TAC [REAL_MUL_GT], sufficient2;
      now [backward]
        assume &0 < LAST p [hyp5];
        thus &0 < LAST p * &(degree p)
        proof
          &0 * &0 < LAST p * &(degree p) [sufficient4]
          proof
            &0 <= &0 /\ &0 < LAST p /\ &0 <= &0 /\ &0 < &(degree p) [sufficient5] by (EVERY_ASSUM MP_TAC THEN REAL_ARITH_TAC), hyp, hyp2, hyp5;
          qed by MATCH_MP_TAC REAL_LT_MUL2, sufficient5;
        qed by ONCE_REWRITE_TAC [ARITH_RULE (parse_term "&0 = &0 * &0")], hyp, hyp2, hyp5, sufficient4;
      end;
    qed by EQ_TAC, forward, backward;
  qed by CLAIM (parse_term "&0 < &(degree p)"), hyp, first, second;
qed by ASM_SIMP_TAC [POLY_DIFF_LAST_LEM], hyp, sufficient;
|miz}))]);;
(* }}} *)

let NONCONSTANT_DIFF_NORMAL = prove_by_refinement(
  `!p. nonconstant p ==> normal (poly_diff p)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1204:4:NONCONSTANT_DIFF_NORMAL:0", {miz|!(p:(real)list).
    (nonconstant:(real)list->bool) (p:(real)list)
    ==> (normal:(real)list->bool)
        ((poly_diff:(real)list->(real)list) (p:(real)list)) [1]
proof
  let p be (real)list;
  (nonconstant:(real)list->bool) (p:(real)list)
  ==> (nonconstant:(real)list->bool) (p:(real)list)
  ==> (normal:(real)list->bool)
      ((poly_diff:(real)list->(real)list) (p:(real)list)) [2]
  proof
    assume (nonconstant:(real)list->bool) (p:(real)list) [3];
    (!(x:real). ~((p:(real)list) = [(x:real)]))
    ==> (normal:(real)list->bool) (p:(real)list)
    ==> (normal:(real)list->bool)
        ((poly_diff:(real)list->(real)list) (p:(real)list)) [4]
    proof
      assume !(x:real). ~((p:(real)list) = [(x:real)]) [5];
      assume (normal:(real)list->bool) (p:(real)list) [6];
      1 < (LENGTH:(real)list->num) (p:(real)list) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [NONCONSTANT_LENGTH]),3,6,5;
      1 < (LENGTH:(real)list->num) (p:(real)list)
      ==> 0 <
          (LENGTH:(real)list->num)
          ((poly_diff:(real)list->(real)list) (p:(real)list)) [8]
      proof
        assume 1 < (LENGTH:(real)list->num) (p:(real)list) [9];
        (LENGTH:(real)list->num)
        ((poly_diff:(real)list->(real)list) (p:(real)list)) =
        (PRE:num->num) ((LENGTH:(real)list->num) (p:(real)list)) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [POLY_DIFF_LENGTH]),3,6,5,9;
        1 < (LENGTH:(real)list->num) (p:(real)list)
        ==> (LENGTH:(real)list->num)
            ((poly_diff:(real)list->(real)list) (p:(real)list)) =
            (PRE:num->num) ((LENGTH:(real)list->num) (p:(real)list))
        ==> 0 <
            (LENGTH:(real)list->num)
            ((poly_diff:(real)list->(real)list) (p:(real)list)) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),3,6,5;
        (LENGTH:(real)list->num)
        ((poly_diff:(real)list->(real)list) (p:(real)list)) =
        (PRE:num->num) ((LENGTH:(real)list->num) (p:(real)list))
        ==> 0 <
            (LENGTH:(real)list->num)
            ((poly_diff:(real)list->(real)list) (p:(real)list)) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),3,6,5,9,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CLAIM (parse_term "LENGTH (poly_diff p) = PRE (LENGTH p)")),3,6,5,9,10,12;
      0 <
      (LENGTH:(real)list->num)
      ((poly_diff:(real)list->(real)list) (p:(real)list)) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CLAIM (parse_term "1 < LENGTH p")),3,6,5,7,8;
      (LAST:(real)list->real)
      ((poly_diff:(real)list->(real)list) (p:(real)list)) =
      (real_of_num:num->real)0
      ==> (F:bool) [14]
      proof
        assume (LAST:(real)list->real)
               ((poly_diff:(real)list->(real)list) (p:(real)list)) =
               (real_of_num:num->real)0 [15];
        (real_lt:real->real->bool)
        ((LAST:(real)list->real) (p:(real)list))
        ((real_of_num:num->real)0)
        ==> (F:bool) [16]
        proof
          assume (real_lt:real->real->bool)
                 ((LAST:(real)list->real) (p:(real)list))
                 ((real_of_num:num->real)0) [17];
          (real_lt:real->real->bool)
          ((LAST:(real)list->real)
          ((poly_diff:(real)list->(real)list) (p:(real)list)))
          ((real_of_num:num->real)0) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [POLY_DIFF_LAST_LT]),3,6,5,15,17;
          ~(real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((real_of_num:num->real)0) [19]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REAL_ARITH_TAC),3,6,5,15,17;
          (real_lt:real->real->bool)
          ((LAST:(real)list->real)
          ((poly_diff:(real)list->(real)list) (p:(real)list)))
          ((real_of_num:num->real)0)
          ==> (F:bool) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,5,15,17,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CLAIM (parse_term "LAST (poly_diff p) < &0")),3,6,5,15,17,18,20;
        ~(real_lt:real->real->bool)
         ((LAST:(real)list->real) (p:(real)list))
         ((real_of_num:num->real)0)
        ==> (F:bool) [21]
        proof
          assume ~(real_lt:real->real->bool)
                  ((LAST:(real)list->real) (p:(real)list))
                  ((real_of_num:num->real)0) [22];
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((LAST:(real)list->real) (p:(real)list))
          ==> (F:bool) [23]
          proof
            assume (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((LAST:(real)list->real) (p:(real)list)) [24];
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((LAST:(real)list->real) (p:(real)list)) \/
            (real_of_num:num->real)0 =
            (LAST:(real)list->real) (p:(real)list)
            ==> (F:bool) [25]
            proof
              assume (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((LAST:(real)list->real) (p:(real)list)) \/
                     (real_of_num:num->real)0 =
                     (LAST:(real)list->real) (p:(real)list) [26];
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((LAST:(real)list->real) (p:(real)list))
              ==> (F:bool) [27]
              proof
                assume (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((LAST:(real)list->real) (p:(real)list)) [28];
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((LAST:(real)list->real)
                ((poly_diff:(real)list->(real)list) (p:(real)list))) [29]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [POLY_DIFF_LAST_GT]),3,6,5,15,28;
                ~(real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((real_of_num:num->real)0) [30]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REAL_ARITH_TAC),3,6,5,15,28;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((LAST:(real)list->real)
                ((poly_diff:(real)list->(real)list) (p:(real)list)))
                ==> (F:bool) [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,5,15,28,30;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < LAST (poly_diff p)")),3,6,5,15,28,29,31;
              (real_of_num:num->real)0 =
              (LAST:(real)list->real) (p:(real)list)
              ==> (F:bool) [32]
              proof
                assume (real_of_num:num->real)0 =
                       (LAST:(real)list->real) (p:(real)list) [33];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [NORMAL_ID]),3,6,5,15,33;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((LAST:(real)list->real) (p:(real)list)) \/
              (real_of_num:num->real)0 =
              (LAST:(real)list->real) (p:(real)list)
              ==> (F:bool) [34]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (STRIP_TAC),3,6,5,15,27,32;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),3,6,5,15,26,34;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_ASSUMS [REAL_LE_LT]),3,6,5,15,24,25;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_ASSUMS (!REAL_REWRITES)),3,6,5,15,22,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CASES_ON (parse_term "LAST p < &0")),3,6,5,15,16,21;
      ~((LAST:(real)list->real)
        ((poly_diff:(real)list->(real)list) (p:(real)list)) =
        (real_of_num:num->real)0) [35]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),3,6,5,14;
      0 <
      (LENGTH:(real)list->num)
      ((poly_diff:(real)list->(real)list) (p:(real)list)) /\
      ~((LAST:(real)list->real)
        ((poly_diff:(real)list->(real)list) (p:(real)list)) =
        (real_of_num:num->real)0) [36]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (STRIP_TAC),3,6,5,13,35;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC NORMAL_LAST_LENGTH),3,6,5,36;
    (normal:(real)list->bool) (p:(real)list) /\
    (!(x:real). ~((p:(real)list) = [(x:real)]))
    ==> (normal:(real)list->bool)
        ((poly_diff:(real)list->(real)list) (p:(real)list)) [37]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [nonconstant]),3,37;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun x -> then_ (ASSUME_TAC x) (MP_TAC x))),2;
|miz}))]);;
(* }}} *)

let PDIFF_POS_LAST = prove_by_refinement(
  `!p. nonconstant p /\ (?X. !x. X < x ==> &0 < poly (poly_diff p) x) ==> &0 < LAST p`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1237:4:PDIFF_POS_LAST:0", {miz|!(p:(real)list). (nonconstant p /\
(exists X. forall x. X < x ==> &0 < poly (poly_diff p) x)
==> &0 < LAST p)
proof
  now [sufficient]
    let X be real;
    let p be (real)list;
    assume nonconstant p [hyp];
    assume forall x. X < x ==> &0 < poly (poly_diff p) x [hyp2];
    thus &0 < LAST p
    proof
      &0 < LAST (poly_diff p) [first]
      proof
        normal (poly_diff p) /\
        (exists X. forall x. X < x ==> &0 < poly (poly_diff p) x) [sufficient2] by (ASM_SIMP_TAC [NONCONSTANT_DIFF_NORMAL] THEN ASM_MESON_TAC []), hyp, hyp2;
      qed by MATCH_MP_TAC POLY_LAST_GT, sufficient2;
      &0 < LAST (poly_diff p) ==> &0 < LAST p [second]
      proof
        assume &0 < LAST (poly_diff p) [hyp3];
      qed by ASM_SIMP_TAC [GSYM POLY_DIFF_LAST_GT], hyp, hyp3;
    qed by CLAIM (parse_term "&0 < LAST (poly_diff p)"), hyp, hyp2, first, second;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}))]);;
(* }}} *)

let LAST_UNB = prove_by_refinement(
 `!p. nonconstant p /\ &0 < LAST p ==> mono_unbounded_above (\n. poly p (&n))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1251:4:LAST_UNB:0", {miz|forall p.
    nonconstant p /\ &0 < LAST p
    ==> mono_unbounded_above (\n. poly p (&n))
proof
  let p be (real)list;
  assume nonconstant p /\ &0 < LAST p [hyp];
  nonconstant p [part] by MESON_TAC, hyp;
  &0 < LAST p [part2] by MESON_TAC, hyp;
  exists k g.
      &0 < k /\
      (\n. (\n. poly p (&n)) n / g n) --> k /\
      mono_unbounded_above g [sufficient]
  proof
    take &1;
    take \n. LAST p * &n pow degree p;
    &0 < &1 /\
    (\n. poly p (&n) / (LAST p * &n pow degree p)) --> &1 /\
    mono_unbounded_above (\n. LAST p * &n pow degree p) [sufficient2]
    proof
      thus &0 < &1 by REAL_ARITH_TAC, part, part2;
      thus (\n. poly p (&n) / (LAST p * &n pow degree p)) --> &1 /\
      mono_unbounded_above (\n. LAST p * &n pow degree p)
      proof
        thus (\n. poly p (&n) / (LAST p * &n pow degree p)) --> &1
        proof
          normal p [sufficient4] by ASM_MESON_TAC [nonconstant], part, part2;
        qed by MATCH_MP_TAC LIM_POLY2, sufficient4;
        thus mono_unbounded_above (\n. LAST p * &n pow degree p)
        proof
          0 < degree p /\ &0 < LAST p [sufficient3] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [NONCONSTANT_DEGREE]), part, part2;
        qed by MATCH_MP_TAC POW_UNB_CON, sufficient3;
      end;
    end;
  qed by BETA_TAC, part, part2, sufficient2;
qed by MATCH_MP_TAC mua_quotient_limit, sufficient;
|miz}))]);;
(* }}} *)

(* ---------------------------------------------------------------------- *)
(*  Finally, the positive theorems                                        *)
(* ---------------------------------------------------------------------- *)


let POLY_DIFF_UP_RIGHT = prove_by_refinement(
 `nonconstant p /\ (?X. !x. X < x ==> &0 < poly (poly_diff p) x) ==>
   (?Y. !y. Y < y ==> &0 < poly p y)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1276:4:POLY_DIFF_UP_RIGHT:0", {miz|parameter p be (real)list;
(nonconstant:(real)list->bool) (p:(real)list) /\
(?(X:real).
     !(x:real).
         (real_lt:real->real->bool) (X:real) (x:real)
         ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
             ((poly:(real)list->real->real)
              ((poly_diff:(real)list->(real)list) (p:(real)list))
             (x:real)))
==> (?(Y:real).
         !(y:real).
             (real_lt:real->real->bool) (Y:real) (y:real)
             ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (y:real))) [1]
proof
  !(X:real).
      (!(x:real).
           (real_lt:real->real->bool) (X:real) (x:real)
           ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
               ((poly:(real)list->real->real)
                ((poly_diff:(real)list->(real)list) (p:(real)list))
               (x:real)))
      ==> (nonconstant:(real)list->bool) (p:(real)list)
      ==> (?(Y:real).
               !(y:real).
                   (real_lt:real->real->bool) (Y:real) (y:real)
                   ==> (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((poly:(real)list->real->real) (p:(real)list)
                       (y:real))) [2]
  proof
    let X be real;
    assume !(x:real).
               (real_lt:real->real->bool) (X:real) (x:real)
               ==> (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((poly:(real)list->real->real)
                    ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (x:real)) [3];
    assume (nonconstant:(real)list->bool) (p:(real)list) [4];
    (nonconstant:(real)list->bool) (p:(real)list) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((LAST:(real)list->real) (p:(real)list)) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [PDIFF_POS_LAST]),4,3;
    (mono_unbounded_above:(num->real)->bool)
    (\(n:num).
         (poly:(real)list->real->real) (p:(real)list)
         ((real_of_num:num->real)(n:num))) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LAST_UNB),4,3,5;
    !(N:num).
        (!(n:num).
             (N:num) <= (n:num)
             ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((poly:(real)list->real->real) (p:(real)list)
                 ((real_of_num:num->real)(n:num))))
        ==> (?(Y:real).
                 !(y:real).
                     (real_lt:real->real->bool) (Y:real) (y:real)
                     ==> (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((poly:(real)list->real->real) (p:(real)list)
                         (y:real))) [7]
    proof
      let N be num;
      assume !(n:num).
                 (N:num) <= (n:num)
                 ==> (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((poly:(real)list->real->real) (p:(real)list)
                     ((real_of_num:num->real)(n:num))) [8];
      ?(K:num).
          (real_lt:real->real->bool)
          ((real_max:real->real->real) (X:real)
          ((real_of_num:num->real)(N:num)))
          ((real_of_num:num->real)(K:num)) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [REAL_ARCH_SIMPLE_LT]),4,3,8;
      !(K:num).
          (real_lt:real->real->bool)
          ((real_max:real->real->real) (X:real)
          ((real_of_num:num->real)(N:num)))
          ((real_of_num:num->real)(K:num))
          ==> (?(Y:real).
                   !(y:real).
                       (real_lt:real->real->bool) (Y:real) (y:real)
                       ==> (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((poly:(real)list->real->real)
                            (p:(real)list)
                           (y:real))) [10]
      proof
        let K be num;
        assume (real_lt:real->real->bool)
               ((real_max:real->real->real) (X:real)
               ((real_of_num:num->real)(N:num)))
               ((real_of_num:num->real)(K:num)) [11];
        !(y:real).
            (real_lt:real->real->bool) ((real_of_num:num->real)(K:num))
            (y:real)
            ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((poly:(real)list->real->real) (p:(real)list) (y:real)) [12]
        proof
          let y be real;
          assume (real_lt:real->real->bool)
                 ((real_of_num:num->real)(K:num))
                 (y:real) [13];
          ~(real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((poly:(real)list->real->real) (p:(real)list) (y:real))
          ==> (F:bool) [14]
          proof
            assume ~(real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((poly:(real)list->real->real) (p:(real)list)
                    (y:real)) [15];
            (real_le:real->real->bool)
            ((poly:(real)list->real->real) (p:(real)list) (y:real))
            ((real_of_num:num->real)0)
            ==> (F:bool) [16]
            proof
              assume (real_le:real->real->bool)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (y:real))
                     ((real_of_num:num->real)0) [17];
              (real_lt:real->real->bool)
              ((real_of_num:num->real)(N:num))
              (y:real) /\
              (real_lt:real->real->bool) (X:real) (y:real) [18]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC ([REAL_MAX_MAX] @ (!REAL_REWRITES))),4,3,8,11,13,17;
              (real_lt:real->real->bool) (X:real) (y:real)
              ==> (real_lt:real->real->bool)
                  ((real_of_num:num->real)(N:num))
                  (y:real)
              ==> (F:bool) [19]
              proof
                assume (real_lt:real->real->bool) (X:real) (y:real) [20];
                assume (real_lt:real->real->bool)
                       ((real_of_num:num->real)(N:num))
                       (y:real) [21];
                !(x:real).
                    (real_sub:real->real->real)
                    ((poly:(real)list->real->real) (p:(real)list)
                    (y:real))
                    ((poly:(real)list->real->real) (p:(real)list)
                    ((real_of_num:num->real)(K:num))) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real) (y:real)
                    ((real_of_num:num->real)(K:num)))
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (x:real))
                    ==> (real_lt:real->real->bool) (x:real) (y:real)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)(K:num))
                        (x:real)
                    ==> (F:bool) [22]
                proof
                  let x be real;
                  assume (real_sub:real->real->real)
                         ((poly:(real)list->real->real) (p:(real)list)
                         (y:real))
                         ((poly:(real)list->real->real) (p:(real)list)
                         ((real_of_num:num->real)(K:num))) =
                         (real_mul:real->real->real)
                         ((real_sub:real->real->real) (y:real)
                         ((real_of_num:num->real)(K:num)))
                         ((poly:(real)list->real->real)
                          ((poly_diff:(real)list->(real)list)
                          (p:(real)list))
                         (x:real)) [23];
                  assume (real_lt:real->real->bool) (x:real) (y:real) [24];
                  assume (real_lt:real->real->bool)
                         ((real_of_num:num->real)(K:num))
                         (x:real) [25];
                  (real_lt:real->real->bool)
                  ((real_of_num:num->real)(N:num))
                  ((real_of_num:num->real)(K:num)) [26]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_MAX_MAX; REAL_LET_TRANS]),4,3,8,11,13,17,21,20,25,24,23;
                  (real_lt:real->real->bool)
                  ((real_of_num:num->real)(N:num))
                  ((real_of_num:num->real)(K:num))
                  ==> (N:num) <= (K:num) [27]
                  proof
                    assume (real_lt:real->real->bool)
                           ((real_of_num:num->real)(N:num))
                           ((real_of_num:num->real)(K:num)) [28];
                    (N:num) < (K:num) [29]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_OF_NUM_LT]),4,3,8,11,13,17,21,20,25,24,23,28;
                    (N:num) < (K:num) ==> (N:num) <= (K:num) [30]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),4,3,8,11,13,17,21,20,25,24,23,28;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "N:num < K")),4,3,8,11,13,17,21,20,25,24,23,28,29,30;
                  (N:num) <= (K:num) [31]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&N < &K")),4,3,8,11,13,17,21,20,25,24,23,26,27;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((poly:(real)list->real->real) (p:(real)list)
                  ((real_of_num:num->real)(K:num))) [32]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,8,11,13,17,21,20,25,24,23,31;
                  (real_le:real->real->bool)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (y:real))
                  ((real_of_num:num->real)0) /\
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((poly:(real)list->real->real) (p:(real)list)
                  ((real_of_num:num->real)(K:num))) [33]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,8,11,13,17,21,20,25,24,23,32;
                  (real_le:real->real->bool)
                  ((real_sub:real->real->real)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (y:real))
                  ((poly:(real)list->real->real) (p:(real)list)
                  ((real_of_num:num->real)(K:num))))
                  ((real_of_num:num->real)0) [34]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "x <= &0 /\\ &0 < y ==> x - y <= &0"))),4,3,8,11,13,17,21,20,25,24,23,33;
                  (real_le:real->real->bool)
                  ((real_sub:real->real->real)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (y:real))
                  ((poly:(real)list->real->real) (p:(real)list)
                  ((real_of_num:num->real)(K:num))))
                  ((real_of_num:num->real)0)
                  ==> (F:bool) [35]
                  proof
                    assume (real_le:real->real->bool)
                           ((real_sub:real->real->real)
                            ((poly:(real)list->real->real)
                             (p:(real)list)
                            (y:real))
                           ((poly:(real)list->real->real)
                            (p:(real)list)
                           ((real_of_num:num->real)(K:num))))
                           ((real_of_num:num->real)0) [36];
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)(K:num))
                    (y:real)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_sub:real->real->real) (y:real)
                        ((real_of_num:num->real)(K:num))) [37]
                      by MIZ3_HOL_CONTEXT ["Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),4,3,8,11,13,17,21,20,25,24,23,36;
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (y:real)
                    ((real_of_num:num->real)(K:num))) [38]
                      by MIZ3_HOL_BRANCHES ["Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-7" MP_TAC),4,3,8,11,13,17,21,20,25,24,23,36,37;
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (y:real)
                    ((real_of_num:num->real)(K:num)))
                    ==> (F:bool) [39]
                    proof
                      assume (real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             ((real_sub:real->real->real) (y:real)
                             ((real_of_num:num->real)(K:num))) [40];
                      (real_lt:real->real->bool) (X:real) (x:real) [41]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_MAX_MAX; REAL_LET_TRANS; REAL_LT_TRANS]),4,3,8,11,13,17,21,20,25,24,23,36,40;
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x:real)) [42]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,8,11,13,17,21,20,25,24,23,36,40,41;
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x:real))
                      ==> (F:bool) [43]
                      proof
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               ((poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                               (x:real)) [44];
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_of_num:num->real)0) [45]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (TRY REAL_ARITH_TAC),4,3,8,11,13,17,21,20,25,24,23,36,40,44;
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_of_num:num->real)0) /\
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_sub:real->real->real) (y:real)
                        ((real_of_num:num->real)(K:num))) /\
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_of_num:num->real)0) /\
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (p:(real)list))
                        (x:real)) [46]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 4 (REPEAT STRIP_TAC),4,3,8,11,13,17,21,20,25,24,23,36,40,44,45,40,45,44;
                        (real_lt:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_of_num:num->real)0)
                        ((real_of_num:num->real)0))
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real) (y:real)
                         ((real_of_num:num->real)(K:num)))
                        ((poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (p:(real)list))
                        (x:real))) [47]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_MUL2),4,3,8,11,13,17,21,20,25,24,23,36,40,44,46;
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real) (y:real)
                         ((real_of_num:num->real)(K:num)))
                        ((poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (p:(real)list))
                        (x:real))) [48]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ARITH_RULE (parse_term "&0 = &0 * &0")]),4,3,8,11,13,17,21,20,25,24,23,36,40,44,47;
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real) (y:real)
                         ((real_of_num:num->real)(K:num)))
                        ((poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (p:(real)list))
                        (x:real)))
                        ==> (F:bool) [49]
                        proof
                          assume (real_lt:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((real_mul:real->real->real)
                                  ((real_sub:real->real->real) (y:real)
                                  ((real_of_num:num->real)(K:num)))
                                 ((poly:(real)list->real->real)
                                  ((poly_diff:(real)list->(real)list)
                                  (p:(real)list))
                                 (x:real))) [50];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_SOLVE_TAC),4,3,8,11,13,17,21,20,25,24,23,36,40,44,50;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < (y - &K) * poly (poly_diff p) x")),4,3,8,11,13,17,21,20,25,24,23,36,40,44,48,49;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < poly (poly_diff p) x")),4,3,8,11,13,17,21,20,25,24,23,36,40,42,43;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < y - &K")),4,3,8,11,13,17,21,20,25,24,23,36,38,39;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "poly p y - poly p (&K) <= &0")),4,3,8,11,13,17,21,20,25,24,23,34,35;
                (?(x:real).
                     (real_lt:real->real->bool)
                     ((real_of_num:num->real)(K:num))
                     (x:real) /\
                     (real_lt:real->real->bool) (x:real) (y:real) /\
                     (real_sub:real->real->real)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (y:real))
                     ((poly:(real)list->real->real) (p:(real)list)
                     ((real_of_num:num->real)(K:num))) =
                     (real_mul:real->real->real)
                     ((real_sub:real->real->real) (y:real)
                     ((real_of_num:num->real)(K:num)))
                     ((poly:(real)list->real->real)
                      ((poly_diff:(real)list->(real)list)
                      (p:(real)list))
                     (x:real)))
                ==> (F:bool) [51]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,3,8,11,13,17,21,20,22;
                ((real_lt:real->real->bool)
                 ((real_of_num:num->real)(K:num))
                 (y:real)
                 ==> (?(x:real).
                          (real_lt:real->real->bool)
                          ((real_of_num:num->real)(K:num))
                          (x:real) /\
                          (real_lt:real->real->bool) (x:real) (y:real) /\
                          (real_sub:real->real->real)
                          ((poly:(real)list->real->real) (p:(real)list)
                          (y:real))
                          ((poly:(real)list->real->real) (p:(real)list)
                          ((real_of_num:num->real)(K:num))) =
                          (real_mul:real->real->real)
                          ((real_sub:real->real->real) (y:real)
                          ((real_of_num:num->real)(K:num)))
                          ((poly:(real)list->real->real)
                           ((poly_diff:(real)list->(real)list)
                           (p:(real)list))
                          (x:real))))
                ==> (F:bool) [52]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,3,8,11,13,17,21,20,13,51;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "p:real list"; parse_term "&K"; parse_term "y:real"]
     POLY_MVT)),4,3,8,11,13,17,21,20,52;
              (real_lt:real->real->bool)
              ((real_of_num:num->real)(N:num))
              (y:real) /\
              (real_lt:real->real->bool) (X:real) (y:real)
              ==> (F:bool) [53]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),4,3,8,11,13,17,19;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&N < y /\\ X < y")),4,3,8,11,13,17,18,53;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_ASSUMS [REAL_NOT_LT]),4,3,8,11,13,15,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CCONTR_TAC),4,3,8,11,13,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&K")),4,3,8,11,12;
      (?(K:num).
           (real_lt:real->real->bool)
           ((real_max:real->real->real) (X:real)
           ((real_of_num:num->real)(N:num)))
           ((real_of_num:num->real)(K:num)))
      ==> (?(Y:real).
               !(y:real).
                   (real_lt:real->real->bool) (Y:real) (y:real)
                   ==> (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((poly:(real)list->real->real) (p:(real)list)
                       (y:real))) [54]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),4,3,8,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CLAIM (parse_term "?K. max X (&N) < &K")),4,3,8,9,54;
    (?(N:num).
         !(n:num).
             (N:num) <= (n:num)
             ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 ((poly:(real)list->real->real) (p:(real)list)
                 ((real_of_num:num->real)(n:num))))
    ==> (?(Y:real).
             !(y:real).
                 (real_lt:real->real->bool) (Y:real) (y:real)
                 ==> (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (y:real))) [55]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,3,7;
    (!(c:real).
         ?(N:num).
             !(n:num).
                 (N:num) <= (n:num)
                 ==> (real_lt:real->real->bool) (c:real)
                     ((poly:(real)list->real->real) (p:(real)list)
                     ((real_of_num:num->real)(n:num))))
    ==> (?(Y:real).
             !(y:real).
                 (real_lt:real->real->bool) (Y:real) (y:real)
                 ==> (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (y:real))) [56]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (ISPEC (parse_term "&0")))),4,3,55;
    (mono_unbounded_above:(num->real)->bool)
    (\(n:num).
         (poly:(real)list->real->real) (p:(real)list)
         ((real_of_num:num->real)(n:num)))
    ==> (?(Y:real).
             !(y:real).
                 (real_lt:real->real->bool) (Y:real) (y:real)
                 ==> (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (y:real))) [57]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [mono_unbounded_above]),4,3,56;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (CLAIM (parse_term "mono_unbounded_above (\\n. poly p (&n))")),4,3,6,57;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}))]);;
(* }}} *)

let PDIFF_NEG_LAST = prove_by_refinement(
  `!p. nonconstant p /\ (?X. !x. X < x ==> poly (poly_diff p) x < &0) ==> LAST p < &0`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1330:4:PDIFF_NEG_LAST:0", {miz|!(p:(real)list). (nonconstant p /\
(exists X. forall x. X < x ==> poly (poly_diff p) x < &0)
==> LAST p < &0)
proof
  now [sufficient]
    let X be real;
    let p be (real)list;
    assume nonconstant p [hyp];
    assume forall x. X < x ==> poly (poly_diff p) x < &0 [hyp2];
    thus LAST p < &0
    proof
      LAST (poly_diff p) < &0 [first]
      proof
        normal (poly_diff p) /\
        (exists X. forall x. X < x ==> poly (poly_diff p) x < &0) [sufficient2] by (ASM_SIMP_TAC [NONCONSTANT_DIFF_NORMAL] THEN ASM_MESON_TAC []), hyp, hyp2;
      qed by MATCH_MP_TAC POLY_LAST_LT, sufficient2;
      LAST (poly_diff p) < &0 ==> LAST p < &0 [second]
      proof
        assume LAST (poly_diff p) < &0 [hyp3];
      qed by ASM_SIMP_TAC [GSYM POLY_DIFF_LAST_LT], hyp, hyp3;
    qed by CLAIM (parse_term "LAST (poly_diff p) < &0"), hyp, hyp2, first, second;
  end;
qed by REPEAT STRIP_TAC, sufficient;
|miz}))]);;
(* }}} *)

let LAST_UNB_NEG = prove_by_refinement(
 `!p. nonconstant p /\ LAST p < &0 ==> mono_unbounded_below (\n. poly p (&n))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1344:4:LAST_UNB_NEG:0", {miz|forall p.
    nonconstant p /\ LAST p < &0
    ==> mono_unbounded_below (\n. poly p (&n))
proof
  let p be (real)list;
  assume nonconstant p /\ LAST p < &0 [hyp];
  nonconstant p [part] by MESON_TAC, hyp;
  LAST p < &0 [part2] by MESON_TAC, hyp;
  exists k g.
      &0 < k /\
      (\n. (\n. poly p (&n)) n / g n) --> k /\
      mono_unbounded_below g [sufficient]
  proof
    take &1;
    take \n. LAST p * &n pow degree p;
    &0 < &1 /\
    (\n. poly p (&n) / (LAST p * &n pow degree p)) --> &1 /\
    mono_unbounded_below (\n. LAST p * &n pow degree p) [sufficient2]
    proof
      thus &0 < &1 by REAL_ARITH_TAC, part, part2;
      thus (\n. poly p (&n) / (LAST p * &n pow degree p)) --> &1 /\
      mono_unbounded_below (\n. LAST p * &n pow degree p)
      proof
        thus (\n. poly p (&n) / (LAST p * &n pow degree p)) --> &1
        proof
          normal p [sufficient4] by ASM_MESON_TAC [nonconstant], part, part2;
        qed by MATCH_MP_TAC LIM_POLY2, sufficient4;
        thus mono_unbounded_below (\n. LAST p * &n pow degree p)
        proof
          0 < degree p /\ LAST p < &0 [sufficient3] by (ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [NONCONSTANT_DEGREE]), part, part2;
        qed by MATCH_MP_TAC POW_UNBB_CON, sufficient3;
      end;
    end;
  qed by BETA_TAC, part, part2, sufficient2;
qed by MATCH_MP_TAC mua_quotient_limit_neg, sufficient;
|miz}))]);;
(* }}} *)

let POLY_DIFF_DOWN_RIGHT = prove_by_refinement(
 `nonconstant p /\ (?X. !x. X < x ==> poly (poly_diff p) x < &0) ==>
   (?Y. !y. Y < y ==> poly p y < &0)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1364:4:POLY_DIFF_DOWN_RIGHT:0", {miz|parameter p be (real)list;
(nonconstant:(real)list->bool) (p:(real)list) /\
(?(X:real).
     !(x:real).
         (real_lt:real->real->bool) (X:real) (x:real)
         ==> (real_lt:real->real->bool)
             ((poly:(real)list->real->real)
              ((poly_diff:(real)list->(real)list) (p:(real)list))
             (x:real))
             ((real_of_num:num->real)0))
==> (?(Y:real).
         !(y:real).
             (real_lt:real->real->bool) (Y:real) (y:real)
             ==> (real_lt:real->real->bool)
                 ((poly:(real)list->real->real) (p:(real)list)
                 (y:real))
                 ((real_of_num:num->real)0)) [1]
proof
  !(X:real).
      (!(x:real).
           (real_lt:real->real->bool) (X:real) (x:real)
           ==> (real_lt:real->real->bool)
               ((poly:(real)list->real->real)
                ((poly_diff:(real)list->(real)list) (p:(real)list))
               (x:real))
               ((real_of_num:num->real)0))
      ==> (nonconstant:(real)list->bool) (p:(real)list)
      ==> (?(Y:real).
               !(y:real).
                   (real_lt:real->real->bool) (Y:real) (y:real)
                   ==> (real_lt:real->real->bool)
                       ((poly:(real)list->real->real) (p:(real)list)
                       (y:real))
                       ((real_of_num:num->real)0)) [2]
  proof
    let X be real;
    assume !(x:real).
               (real_lt:real->real->bool) (X:real) (x:real)
               ==> (real_lt:real->real->bool)
                   ((poly:(real)list->real->real)
                    ((poly_diff:(real)list->(real)list) (p:(real)list))
                   (x:real))
                   ((real_of_num:num->real)0) [3];
    assume (nonconstant:(real)list->bool) (p:(real)list) [4];
    (nonconstant:(real)list->bool) (p:(real)list) /\
    (real_lt:real->real->bool) ((LAST:(real)list->real) (p:(real)list))
    ((real_of_num:num->real)0) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [PDIFF_NEG_LAST]),4,3;
    (mono_unbounded_below:(num->real)->bool)
    (\(n:num).
         (poly:(real)list->real->real) (p:(real)list)
         ((real_of_num:num->real)(n:num))) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LAST_UNB_NEG),4,3,5;
    !(N:num).
        (!(n:num).
             (N:num) <= (n:num)
             ==> (real_lt:real->real->bool)
                 ((poly:(real)list->real->real) (p:(real)list)
                 ((real_of_num:num->real)(n:num)))
                 ((real_of_num:num->real)0))
        ==> (?(Y:real).
                 !(y:real).
                     (real_lt:real->real->bool) (Y:real) (y:real)
                     ==> (real_lt:real->real->bool)
                         ((poly:(real)list->real->real) (p:(real)list)
                         (y:real))
                         ((real_of_num:num->real)0)) [7]
    proof
      let N be num;
      assume !(n:num).
                 (N:num) <= (n:num)
                 ==> (real_lt:real->real->bool)
                     ((poly:(real)list->real->real) (p:(real)list)
                     ((real_of_num:num->real)(n:num)))
                     ((real_of_num:num->real)0) [8];
      ?(K:num).
          (real_lt:real->real->bool)
          ((real_max:real->real->real) (X:real)
          ((real_of_num:num->real)(N:num)))
          ((real_of_num:num->real)(K:num)) [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [REAL_ARCH_SIMPLE_LT]),4,3,8;
      !(K:num).
          (real_lt:real->real->bool)
          ((real_max:real->real->real) (X:real)
          ((real_of_num:num->real)(N:num)))
          ((real_of_num:num->real)(K:num))
          ==> (?(Y:real).
                   !(y:real).
                       (real_lt:real->real->bool) (Y:real) (y:real)
                       ==> (real_lt:real->real->bool)
                           ((poly:(real)list->real->real)
                            (p:(real)list)
                           (y:real))
                           ((real_of_num:num->real)0)) [10]
      proof
        let K be num;
        assume (real_lt:real->real->bool)
               ((real_max:real->real->real) (X:real)
               ((real_of_num:num->real)(N:num)))
               ((real_of_num:num->real)(K:num)) [11];
        !(y:real).
            (real_lt:real->real->bool) ((real_of_num:num->real)(K:num))
            (y:real)
            ==> (real_lt:real->real->bool)
                ((poly:(real)list->real->real) (p:(real)list) (y:real))
                ((real_of_num:num->real)0) [12]
        proof
          let y be real;
          assume (real_lt:real->real->bool)
                 ((real_of_num:num->real)(K:num))
                 (y:real) [13];
          ~(real_lt:real->real->bool)
           ((poly:(real)list->real->real) (p:(real)list) (y:real))
           ((real_of_num:num->real)0)
          ==> (F:bool) [14]
          proof
            assume ~(real_lt:real->real->bool)
                    ((poly:(real)list->real->real) (p:(real)list)
                    (y:real))
                    ((real_of_num:num->real)0) [15];
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            ((poly:(real)list->real->real) (p:(real)list) (y:real))
            ==> (F:bool) [16]
            proof
              assume (real_le:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (y:real)) [17];
              (real_lt:real->real->bool)
              ((real_of_num:num->real)(N:num))
              (y:real) /\
              (real_lt:real->real->bool) (X:real) (y:real) [18]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC ([REAL_MAX_MAX] @ (!REAL_REWRITES))),4,3,8,11,13,17;
              (real_lt:real->real->bool) (X:real) (y:real)
              ==> (real_lt:real->real->bool)
                  ((real_of_num:num->real)(N:num))
                  (y:real)
              ==> (F:bool) [19]
              proof
                assume (real_lt:real->real->bool) (X:real) (y:real) [20];
                assume (real_lt:real->real->bool)
                       ((real_of_num:num->real)(N:num))
                       (y:real) [21];
                !(x:real).
                    (real_sub:real->real->real)
                    ((poly:(real)list->real->real) (p:(real)list)
                    (y:real))
                    ((poly:(real)list->real->real) (p:(real)list)
                    ((real_of_num:num->real)(K:num))) =
                    (real_mul:real->real->real)
                    ((real_sub:real->real->real) (y:real)
                    ((real_of_num:num->real)(K:num)))
                    ((poly:(real)list->real->real)
                     ((poly_diff:(real)list->(real)list)
                     (p:(real)list))
                    (x:real))
                    ==> (real_lt:real->real->bool) (x:real) (y:real)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)(K:num))
                        (x:real)
                    ==> (F:bool) [22]
                proof
                  let x be real;
                  assume (real_sub:real->real->real)
                         ((poly:(real)list->real->real) (p:(real)list)
                         (y:real))
                         ((poly:(real)list->real->real) (p:(real)list)
                         ((real_of_num:num->real)(K:num))) =
                         (real_mul:real->real->real)
                         ((real_sub:real->real->real) (y:real)
                         ((real_of_num:num->real)(K:num)))
                         ((poly:(real)list->real->real)
                          ((poly_diff:(real)list->(real)list)
                          (p:(real)list))
                         (x:real)) [23];
                  assume (real_lt:real->real->bool) (x:real) (y:real) [24];
                  assume (real_lt:real->real->bool)
                         ((real_of_num:num->real)(K:num))
                         (x:real) [25];
                  (real_lt:real->real->bool)
                  ((real_of_num:num->real)(N:num))
                  ((real_of_num:num->real)(K:num)) [26]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC ((!REAL_REWRITES) @ (!NUM_REWRITES))),4,3,8,11,13,17,21,20,25,24,23;
                  (real_lt:real->real->bool)
                  ((real_of_num:num->real)(N:num))
                  ((real_of_num:num->real)(K:num))
                  ==> (N:num) <= (K:num) [27]
                  proof
                    assume (real_lt:real->real->bool)
                           ((real_of_num:num->real)(N:num))
                           ((real_of_num:num->real)(K:num)) [28];
                    (N:num) < (K:num) [29]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_OF_NUM_LT]),4,3,8,11,13,17,21,20,25,24,23,28;
                    (N:num) < (K:num) ==> (N:num) <= (K:num) [30]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),4,3,8,11,13,17,21,20,25,24,23,28;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "N:num < K")),4,3,8,11,13,17,21,20,25,24,23,28,29,30;
                  (N:num) <= (K:num) [31]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&N < &K")),4,3,8,11,13,17,21,20,25,24,23,26,27;
                  (real_lt:real->real->bool)
                  ((poly:(real)list->real->real) (p:(real)list)
                  ((real_of_num:num->real)(K:num)))
                  ((real_of_num:num->real)0) [32]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,8,11,13,17,21,20,25,24,23,31;
                  (real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((poly:(real)list->real->real) (p:(real)list)
                  (y:real)) /\
                  (real_lt:real->real->bool)
                  ((poly:(real)list->real->real) (p:(real)list)
                  ((real_of_num:num->real)(K:num)))
                  ((real_of_num:num->real)0) [33]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,8,11,13,17,21,20,25,24,23,32;
                  (real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((real_sub:real->real->real)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (y:real))
                  ((poly:(real)list->real->real) (p:(real)list)
                  ((real_of_num:num->real)(K:num)))) [34]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REAL_ARITH (parse_term "&0 <= x /\\ y < &0 ==> &0 <= x - y"))),4,3,8,11,13,17,21,20,25,24,23,33;
                  (real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((real_sub:real->real->real)
                   ((poly:(real)list->real->real) (p:(real)list)
                   (y:real))
                  ((poly:(real)list->real->real) (p:(real)list)
                  ((real_of_num:num->real)(K:num))))
                  ==> (F:bool) [35]
                  proof
                    assume (real_le:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((real_sub:real->real->real)
                            ((poly:(real)list->real->real)
                             (p:(real)list)
                            (y:real))
                           ((poly:(real)list->real->real)
                            (p:(real)list)
                           ((real_of_num:num->real)(K:num)))) [36];
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)(K:num))
                    (y:real)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_sub:real->real->real) (y:real)
                        ((real_of_num:num->real)(K:num))) [37]
                      by MIZ3_HOL_CONTEXT ["Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),4,3,8,11,13,17,21,20,25,24,23,36;
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (y:real)
                    ((real_of_num:num->real)(K:num))) [38]
                      by MIZ3_HOL_BRANCHES ["Z-11"; "Z-10"; "Z-9"; "Z-8"; "Z-7"; "Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-7" MP_TAC),4,3,8,11,13,17,21,20,25,24,23,36,37;
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_sub:real->real->real) (y:real)
                    ((real_of_num:num->real)(K:num)))
                    ==> (F:bool) [39]
                    proof
                      assume (real_lt:real->real->bool)
                             ((real_of_num:num->real)0)
                             ((real_sub:real->real->real) (y:real)
                             ((real_of_num:num->real)(K:num))) [40];
                      (real_lt:real->real->bool) (X:real) (x:real) [41]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_SOLVE_TAC),4,3,8,11,13,17,21,20,25,24,23,36,40;
                      (real_lt:real->real->bool)
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x:real))
                      ((real_of_num:num->real)0) [42]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),4,3,8,11,13,17,21,20,25,24,23,36,40,41;
                      (real_lt:real->real->bool)
                      ((poly:(real)list->real->real)
                       ((poly_diff:(real)list->(real)list)
                       (p:(real)list))
                      (x:real))
                      ((real_of_num:num->real)0)
                      ==> (F:bool) [43]
                      proof
                        assume (real_lt:real->real->bool)
                               ((poly:(real)list->real->real)
                                ((poly_diff:(real)list->(real)list)
                                (p:(real)list))
                               (x:real))
                               ((real_of_num:num->real)0) [44];
                        (real_lt:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real) (y:real)
                         ((real_of_num:num->real)(K:num)))
                        ((poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (p:(real)list))
                        (x:real)))
                        ((real_of_num:num->real)0) [45]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_MUL_LT]),4,3,8,11,13,17,21,20,25,24,23,36,40,44;
                        (real_lt:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_sub:real->real->real) (y:real)
                         ((real_of_num:num->real)(K:num)))
                        ((poly:(real)list->real->real)
                         ((poly_diff:(real)list->(real)list)
                         (p:(real)list))
                        (x:real)))
                        ((real_of_num:num->real)0)
                        ==> (F:bool) [46]
                        proof
                          assume (real_lt:real->real->bool)
                                 ((real_mul:real->real->real)
                                  ((real_sub:real->real->real) (y:real)
                                  ((real_of_num:num->real)(K:num)))
                                 ((poly:(real)list->real->real)
                                  ((poly_diff:(real)list->(real)list)
                                  (p:(real)list))
                                 (x:real)))
                                 ((real_of_num:num->real)0) [47];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_SOLVE_TAC),4,3,8,11,13,17,21,20,25,24,23,36,40,44,47;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "(y - &K) * poly (poly_diff p) x < &0")),4,3,8,11,13,17,21,20,25,24,23,36,40,44,45,46;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "poly (poly_diff p) x < &0")),4,3,8,11,13,17,21,20,25,24,23,36,40,42,43;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < y - &K")),4,3,8,11,13,17,21,20,25,24,23,36,38,39;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 <= poly p y - poly p (&K)")),4,3,8,11,13,17,21,20,25,24,23,34,35;
                (?(x:real).
                     (real_lt:real->real->bool)
                     ((real_of_num:num->real)(K:num))
                     (x:real) /\
                     (real_lt:real->real->bool) (x:real) (y:real) /\
                     (real_sub:real->real->real)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (y:real))
                     ((poly:(real)list->real->real) (p:(real)list)
                     ((real_of_num:num->real)(K:num))) =
                     (real_mul:real->real->real)
                     ((real_sub:real->real->real) (y:real)
                     ((real_of_num:num->real)(K:num)))
                     ((poly:(real)list->real->real)
                      ((poly_diff:(real)list->(real)list)
                      (p:(real)list))
                     (x:real)))
                ==> (F:bool) [48]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,3,8,11,13,17,21,20,22;
                ((real_lt:real->real->bool)
                 ((real_of_num:num->real)(K:num))
                 (y:real)
                 ==> (?(x:real).
                          (real_lt:real->real->bool)
                          ((real_of_num:num->real)(K:num))
                          (x:real) /\
                          (real_lt:real->real->bool) (x:real) (y:real) /\
                          (real_sub:real->real->real)
                          ((poly:(real)list->real->real) (p:(real)list)
                          (y:real))
                          ((poly:(real)list->real->real) (p:(real)list)
                          ((real_of_num:num->real)(K:num))) =
                          (real_mul:real->real->real)
                          ((real_sub:real->real->real) (y:real)
                          ((real_of_num:num->real)(K:num)))
                          ((poly:(real)list->real->real)
                           ((poly_diff:(real)list->(real)list)
                           (p:(real)list))
                          (x:real))))
                ==> (F:bool) [49]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),4,3,8,11,13,17,21,20,13,48;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "p:real list"; parse_term "&K"; parse_term "y:real"]
     POLY_MVT)),4,3,8,11,13,17,21,20,49;
              (real_lt:real->real->bool)
              ((real_of_num:num->real)(N:num))
              (y:real) /\
              (real_lt:real->real->bool) (X:real) (y:real)
              ==> (F:bool) [50]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),4,3,8,11,13,17,19;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&N < y /\\ X < y")),4,3,8,11,13,17,18,50;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_ASSUMS [REAL_NOT_LT]),4,3,8,11,13,15,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (CCONTR_TAC),4,3,8,11,13,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&K")),4,3,8,11,12;
      (?(K:num).
           (real_lt:real->real->bool)
           ((real_max:real->real->real) (X:real)
           ((real_of_num:num->real)(N:num)))
           ((real_of_num:num->real)(K:num)))
      ==> (?(Y:real).
               !(y:real).
                   (real_lt:real->real->bool) (Y:real) (y:real)
                   ==> (real_lt:real->real->bool)
                       ((poly:(real)list->real->real) (p:(real)list)
                       (y:real))
                       ((real_of_num:num->real)0)) [51]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),4,3,8,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CLAIM (parse_term "?K. max X (&N) < &K")),4,3,8,9,51;
    (?(N:num).
         !(n:num).
             (N:num) <= (n:num)
             ==> (real_lt:real->real->bool)
                 ((poly:(real)list->real->real) (p:(real)list)
                 ((real_of_num:num->real)(n:num)))
                 ((real_of_num:num->real)0))
    ==> (?(Y:real).
             !(y:real).
                 (real_lt:real->real->bool) (Y:real) (y:real)
                 ==> (real_lt:real->real->bool)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (y:real))
                     ((real_of_num:num->real)0)) [52]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,3,7;
    (!(c:real).
         ?(N:num).
             !(n:num).
                 (N:num) <= (n:num)
                 ==> (real_lt:real->real->bool)
                     ((poly:(real)list->real->real) (p:(real)list)
                     ((real_of_num:num->real)(n:num)))
                     (c:real))
    ==> (?(Y:real).
             !(y:real).
                 (real_lt:real->real->bool) (Y:real) (y:real)
                 ==> (real_lt:real->real->bool)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (y:real))
                     ((real_of_num:num->real)0)) [53]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (ISPEC (parse_term "&0")))),4,3,52;
    (mono_unbounded_below:(num->real)->bool)
    (\(n:num).
         (poly:(real)list->real->real) (p:(real)list)
         ((real_of_num:num->real)(n:num)))
    ==> (?(Y:real).
             !(y:real).
                 (real_lt:real->real->bool) (Y:real) (y:real)
                 ==> (real_lt:real->real->bool)
                     ((poly:(real)list->real->real) (p:(real)list)
                     (y:real))
                     ((real_of_num:num->real)0)) [54]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [mono_unbounded_below]),4,3,53;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 2 (CLAIM (parse_term "mono_unbounded_below (\\n. poly p (&n))")),4,3,6,54;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}))]);;
(* }}} *)

(* ---------------------------------------------------------------------- *)
(*  Now the negative ones                                                 *)
(* ---------------------------------------------------------------------- *)

let UNB_LEFT_EVEN = prove_by_refinement(
 `!k. 0 < k /\ EVEN k ==> mono_unbounded_above (\n. (-- &n) pow k)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1421:4:UNB_LEFT_EVEN:0", {miz|forall k. 0 < k /\ EVEN k ==> mono_unbounded_above (\n. -- &n pow k)
proof
  let k be num;
  assume 0 < k /\ EVEN k [hyp];
  0 < k [part] by MESON_TAC, hyp;
  EVEN k [part2] by MESON_TAC, hyp;
  mono_unbounded_above (\n. &n pow k) [sufficient] by MATCH_MP_TAC POW_UNB, part;
qed by ASM_REWRITE_TAC [REAL_POW_NEG], part, part2, sufficient;
|miz}))]);;
(* }}} *)

let UNB_LEFT_ODD = prove_by_refinement(
 `!k. 0 < k /\ ODD k ==> mono_unbounded_below (\n. (-- &n) pow k)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1432:4:UNB_LEFT_ODD:0", {miz|forall k. 0 < k /\ ODD k ==> mono_unbounded_below (\n. -- &n pow k)
proof
  let k be num;
  assume 0 < k /\ ODD k [hyp];
  0 < k [part] by MESON_TAC, hyp;
  ODD k [part2] by MESON_TAC, hyp;
  now [sufficient]
    assume ~EVEN k [hyp2];
    thus mono_unbounded_below (\n. -- &n pow k)
    proof
      mono_unbounded_below (\n. --(&n pow k)) [sufficient2]
      proof
        mono_unbounded_above (\n. &n pow k) [sufficient3] by MATCH_MP_TAC POW_UNB, part;
      qed by MATCH_EQ_MP_TAC mua_neg, part, hyp2, sufficient3;
    qed by ASM_REWRITE_TAC [REAL_POW_NEG], part, hyp2, sufficient2;
  end;
qed by REWRITE_ASSUMS [GSYM NOT_EVEN], part, part2, sufficient;
|miz}))]);;
(* }}} *)

let EVEN_CONS = prove_by_refinement(
  `!t h. ODD (LENGTH (CONS h t)) = EVEN (LENGTH t)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1445:4:EVEN_CONS:0", {miz|!(t:(?181543)list) (h:?181543). (ODD (LENGTH (CONS h t)) <=> EVEN (LENGTH t))
proof
  forall (h :?181543).
      ODD (LENGTH [(h :?181543)]) <=> EVEN (LENGTH ([] :(?181543)list)) [base] by ASM_MESON_TAC [LENGTH_SING; LENGTH; EVEN; ODD; ONE];
  now [step]
    let h be ?181543;
    let t be (?181543)list;
    assume forall h. ODD (LENGTH (CONS h t)) <=> EVEN (LENGTH t) [hyp];
    thus forall h'.
        ODD (LENGTH (CONS h' (CONS h t))) <=> EVEN (LENGTH (CONS h t)) by ASM_MESON_TAC [LENGTH_SING; LENGTH; EVEN; ODD; ONE], hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))]);;
(* }}} *)

let ODD_CONS = prove_by_refinement(
  `!t h. EVEN (LENGTH (CONS h t)) = ODD (LENGTH t)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1454:4:ODD_CONS:0", {miz|!(t:(?181564)list) (h:?181564). (EVEN (LENGTH (CONS h t)) <=> ODD (LENGTH t))
proof
  forall (h :?181564).
      EVEN (LENGTH [(h :?181564)]) <=> ODD (LENGTH ([] :(?181564)list)) [base] by ASM_MESON_TAC [LENGTH_SING; LENGTH; EVEN; ODD; ONE];
  now [step]
    let h be ?181564;
    let t be (?181564)list;
    assume forall h. EVEN (LENGTH (CONS h t)) <=> ODD (LENGTH t) [hyp];
    thus forall h'.
        EVEN (LENGTH (CONS h' (CONS h t))) <=> ODD (LENGTH (CONS h t)) by ASM_MESON_TAC [LENGTH_SING; LENGTH; EVEN; ODD; ONE], hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))]);;
(* }}} *)

let MUA_DIV_CONST = prove_by_refinement(
  `!a b p. mono_unbounded_above (\n. p n) ==> (\n. a / (b + p n)) --> &0`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1463:4:MUA_DIV_CONST:0", {miz|!(a:real) (b:real) (p:num->real).
    (mono_unbounded_above:(num->real)->bool)
    (\(n:num). (p:num->real) (n:num))
    ==> (\(n:num).
             (real_div:real->real->real) (a:real)
             ((real_add:real->real->real) (b:real)
             ((p:num->real) (n:num)))) tends_num_real
        (real_of_num:num->real)0 [1]
proof
  !(a:real) (b:real) (e:real) (p:num->real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
      ==> (!(c:real).
               ?(N:num).
                   !(n:num).
                       (N:num) <= (n:num)
                       ==> (real_lt:real->real->bool) (c:real)
                           ((p:num->real) (n:num)))
      ==> (?(N:num).
               !(n:num).
                   (n:num) >= (N:num)
                   ==> (real_lt:real->real->bool)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real)
                        ((real_div:real->real->real) (a:real)
                        ((real_add:real->real->real) (b:real)
                        ((p:num->real) (n:num))))
                       ((real_of_num:num->real)0)))
                       (e:real)) [2]
  proof
    let a b e be real;
    let p be num->real;
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (e:real) [3];
    assume !(c:real).
               ?(N:num).
                   !(n:num).
                       (N:num) <= (n:num)
                       ==> (real_lt:real->real->bool) (c:real)
                           ((p:num->real) (n:num)) [4];
    (a:real) = (real_of_num:num->real)0
    ==> (?(N:num).
             !(n:num).
                 (n:num) >= (N:num)
                 ==> (real_lt:real->real->bool)
                     ((real_abs:real->real)
                     ((real_div:real->real->real) (a:real)
                     ((real_add:real->real->real) (b:real)
                     ((p:num->real) (n:num)))))
                     (e:real)) [5]
    proof
      assume (a:real) = (real_of_num:num->real)0 [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [real_div; REAL_MUL_LZERO; ABS_0]),4,3,6;
    ~((a:real) = (real_of_num:num->real)0)
    ==> (?(N:num).
             !(n:num).
                 (n:num) >= (N:num)
                 ==> (real_lt:real->real->bool)
                     ((real_abs:real->real)
                     ((real_div:real->real->real) (a:real)
                     ((real_add:real->real->real) (b:real)
                     ((p:num->real) (n:num)))))
                     (e:real)) [7]
    proof
      assume ~((a:real) = (real_of_num:num->real)0) [8];
      !(k:real).
          (real_max:real->real->real) ((real_of_num:num->real)1)
          ((real_sub:real->real->real)
           ((real_div:real->real->real)
            ((real_abs:real->real) (a:real))
           (e:real))
          (b:real)) =
          (k:real)
          ==> (?(N:num).
                   !(n:num).
                       (n:num) >= (N:num)
                       ==> (real_lt:real->real->bool)
                           ((real_abs:real->real)
                           ((real_div:real->real->real) (a:real)
                           ((real_add:real->real->real) (b:real)
                           ((p:num->real) (n:num)))))
                           (e:real)) [9]
      proof
        let k be real;
        assume (real_max:real->real->real) ((real_of_num:num->real)1)
               ((real_sub:real->real->real)
                ((real_div:real->real->real)
                 ((real_abs:real->real) (a:real))
                (e:real))
               (b:real)) =
               (k:real) [10];
        !(N:num).
            (!(n:num).
                 (N:num) <= (n:num)
                 ==> (real_lt:real->real->bool) (k:real)
                     ((p:num->real) (n:num)))
            ==> (?(N:num).
                     !(n:num).
                         (n:num) >= (N:num)
                         ==> (real_lt:real->real->bool)
                             ((real_abs:real->real)
                             ((real_div:real->real->real) (a:real)
                             ((real_add:real->real->real) (b:real)
                             ((p:num->real) (n:num)))))
                             (e:real)) [11]
        proof
          let N be num;
          assume !(n:num).
                     (N:num) <= (n:num)
                     ==> (real_lt:real->real->bool) (k:real)
                         ((p:num->real) (n:num)) [12];
          !(n:num).
              (n:num) >= (N:num)
              ==> (real_lt:real->real->bool)
                  ((real_abs:real->real)
                  ((real_div:real->real->real) (a:real)
                  ((real_add:real->real->real) (b:real)
                  ((p:num->real) (n:num)))))
                  (e:real) [13]
          proof
            let n be num;
            assume (n:num) >= (N:num) [14];
            (N:num) <= (n:num)
            ==> (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_div:real->real->real) (a:real)
                ((real_add:real->real->real) (b:real)
                ((p:num->real) (n:num)))))
                (e:real) [15]
            proof
              assume (N:num) <= (n:num) [16];
              (real_lt:real->real->bool) (k:real)
              ((p:num->real) (n:num))
              ==> (real_lt:real->real->bool)
                  ((real_abs:real->real)
                  ((real_div:real->real->real) (a:real)
                  ((real_add:real->real->real) (b:real)
                  ((p:num->real) (n:num)))))
                  (e:real) [17]
              proof
                assume (real_lt:real->real->bool) (k:real)
                       ((p:num->real) (n:num)) [18];
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_abs:real->real) (a:real)) [19]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_ABS_NZ]),4,3,8,10,18;
                (real_le:real->real->bool)
                ((real_sub:real->real->real)
                 ((real_div:real->real->real)
                  ((real_abs:real->real) (a:real))
                 (e:real))
                (b:real))
                (k:real) [20]
                  by MIZ3_HOL_CONTEXT ["Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (ASM_MESON_TAC [REAL_MAX_MAX]),4,3,8,10,18;
                (real_le:real->real->bool)
                ((real_sub:real->real->real)
                 ((real_div:real->real->real)
                  ((real_abs:real->real) (a:real))
                 (e:real))
                (b:real))
                (k:real)
                ==> (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_add:real->real->real) (b:real) (k:real)) [21]
                proof
                  assume (real_le:real->real->bool)
                         ((real_sub:real->real->real)
                          ((real_div:real->real->real)
                           ((real_abs:real->real) (a:real))
                          (e:real))
                         (b:real))
                         (k:real) [22];
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_abs:real->real) (a:real)) /\
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_inv:real->real) (e:real)) [23]
                    by MIZ3_HOL_CONTEXT ["Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""] (ASM_MESON_TAC [REAL_INV_POS; REAL_ABS_NZ]),4,3,8,10,18,22;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_mul:real->real->real)
                   ((real_abs:real->real) (a:real))
                  ((real_inv:real->real) (e:real))) [24]
                    by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""] 1 (MATCH_MP_TAC REAL_LT_MUL),4,3,8,10,18,22,23;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_div:real->real->real)
                   ((real_abs:real->real) (a:real))
                  (e:real)) [25]
                    by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""] 1 (REWRITE_TAC [real_div]),4,3,8,10,18,22,24;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_div:real->real->real)
                   ((real_abs:real->real) (a:real))
                  (e:real))
                  ==> (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_add:real->real->real) (b:real) (k:real)) [26]
                  proof
                    assume (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((real_div:real->real->real)
                            ((real_abs:real->real) (a:real))
                           (e:real)) [27];
                    (real_le:real->real->bool)
                    ((real_sub:real->real->real)
                     ((real_div:real->real->real)
                      ((real_abs:real->real) (a:real))
                     (e:real))
                    (b:real))
                    (k:real)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_div:real->real->real)
                         ((real_abs:real->real) (a:real))
                        (e:real))
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_add:real->real->real) (b:real) (k:real)) [28]
                      by MIZ3_HOL_CONTEXT ["Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),4,3,8,10,18;
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_div:real->real->real)
                     ((real_abs:real->real) (a:real))
                    (e:real))
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_add:real->real->real) (b:real) (k:real)) [29]
                      by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""] 1 (POP_ASSUM MP_TAC),4,3,8,10,18,22,28;
                  qed
                    by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (POP_ASSUM MP_TAC),4,3,8,10,18,22,27,29;
                qed
                  by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""] 2 (CLAIM (parse_term "&0 < abs a / e")),4,3,8,10,18,22,25,26;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_add:real->real->real) (b:real) (k:real)) [30]
                  by MIZ3_HOL_BRANCHES ["Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 2 (CLAIM (parse_term "(abs a / e - b) <= k")),4,3,8,10,18,20,21;
                (real_le:real->real->bool)
                ((real_sub:real->real->real)
                 ((real_div:real->real->real)
                  ((real_abs:real->real) (a:real))
                 (e:real))
                (b:real))
                (k:real)
                ==> (real_le:real->real->bool)
                    ((real_neg:real->real) (b:real))
                    (k:real) [31]
                proof
                  assume (real_le:real->real->bool)
                         ((real_sub:real->real->real)
                          ((real_div:real->real->real)
                           ((real_abs:real->real) (a:real))
                          (e:real))
                         (b:real))
                         (k:real) [32];
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_abs:real->real) (a:real)) /\
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_inv:real->real) (e:real)) [33]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_INV_POS; REAL_ABS_NZ]),4,3,8,10,18,32;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_mul:real->real->real)
                   ((real_abs:real->real) (a:real))
                  ((real_inv:real->real) (e:real))) [34]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_MUL),4,3,8,10,18,32,33;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_div:real->real->real)
                   ((real_abs:real->real) (a:real))
                  (e:real)) [35]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div]),4,3,8,10,18,32,34;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_div:real->real->real)
                   ((real_abs:real->real) (a:real))
                  (e:real))
                  ==> (real_le:real->real->bool)
                      ((real_neg:real->real) (b:real))
                      (k:real) [36]
                  proof
                    assume (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((real_div:real->real->real)
                            ((real_abs:real->real) (a:real))
                           (e:real)) [37];
                    (real_le:real->real->bool)
                    ((real_sub:real->real->real)
                     ((real_div:real->real->real)
                      ((real_abs:real->real) (a:real))
                     (e:real))
                    (b:real))
                    (k:real)
                    ==> (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((real_div:real->real->real)
                         ((real_abs:real->real) (a:real))
                        (e:real))
                    ==> (real_le:real->real->bool)
                        ((real_neg:real->real) (b:real))
                        (k:real) [38]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,3,8,10,18;
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_div:real->real->real)
                     ((real_abs:real->real) (a:real))
                    (e:real))
                    ==> (real_le:real->real->bool)
                        ((real_neg:real->real) (b:real))
                        (k:real) [39]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),4,3,8,10,18,32,38;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),4,3,8,10,18,32,37,39;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < abs a / e")),4,3,8,10,18,32,35,36;
                (real_le:real->real->bool)
                ((real_neg:real->real) (b:real))
                (k:real) [40]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CLAIM (parse_term "(abs a / e - b) <= k")),4,3,8,10,18,20,31;
                (real_le:real->real->bool)
                ((real_neg:real->real) (b:real))
                (k:real) /\
                (real_lt:real->real->bool) (k:real)
                ((p:num->real) (n:num)) [41]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,8,10,18,40;
                ?(y:real).
                    (real_le:real->real->bool)
                    ((real_neg:real->real) (b:real))
                    (y:real) /\
                    (real_lt:real->real->bool) (y:real)
                    ((p:num->real) (n:num)) [42]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "k")),4,3,8,10,18,41;
                (real_lt:real->real->bool)
                ((real_neg:real->real) (b:real))
                ((p:num->real) (n:num)) [43]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LET_TRANS),4,3,8,10,18,42;
                (real_lt:real->real->bool)
                ((real_neg:real->real) (b:real))
                ((p:num->real) (n:num))
                ==> (real_lt:real->real->bool)
                    ((real_add:real->real->real) (b:real) (k:real))
                    ((real_abs:real->real)
                    ((real_add:real->real->real) (b:real)
                    ((p:num->real) (n:num)))) [44]
                proof
                  assume (real_lt:real->real->bool)
                         ((real_neg:real->real) (b:real))
                         ((p:num->real) (n:num)) [45];
                  (real_lt:real->real->bool)
                  ((real_neg:real->real) (b:real))
                  ((p:num->real) (n:num))
                  ==> (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((real_add:real->real->real) (b:real)
                      ((p:num->real) (n:num))) [46]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,3,8,10,18;
                  (real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((real_add:real->real->real) (b:real)
                  ((p:num->real) (n:num))) [47]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),4,3,8,10,18,45,46;
                  (real_abs:real->real)
                  ((real_add:real->real->real) (b:real)
                  ((p:num->real) (n:num))) =
                  (real_add:real->real->real) (b:real)
                  ((p:num->real) (n:num)) [48]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_EQ_MP_TAC REAL_ABS_REFL),4,3,8,10,18,45,47;
                  (real_lt:real->real->bool) (k:real)
                  ((p:num->real) (n:num))
                  ==> (real_lt:real->real->bool)
                      ((real_neg:real->real) (b:real))
                      ((p:num->real) (n:num))
                  ==> (real_lt:real->real->bool)
                      ((real_add:real->real->real) (b:real) (k:real))
                      ((real_add:real->real->real) (b:real)
                      ((p:num->real) (n:num))) [49]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),4,3,8,10;
                  (real_lt:real->real->bool)
                  ((real_neg:real->real) (b:real))
                  ((p:num->real) (n:num))
                  ==> (real_lt:real->real->bool)
                      ((real_add:real->real->real) (b:real) (k:real))
                      ((real_add:real->real->real) (b:real)
                      ((p:num->real) (n:num))) [50]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),4,3,8,10,18,49;
                  (real_lt:real->real->bool)
                  ((real_add:real->real->real) (b:real) (k:real))
                  ((real_add:real->real->real) (b:real)
                  ((p:num->real) (n:num))) [51]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),4,3,8,10,18,45,50;
                  (real_abs:real->real)
                  ((real_add:real->real->real) (b:real)
                  ((p:num->real) (n:num))) =
                  (real_add:real->real->real) (b:real)
                  ((p:num->real) (n:num))
                  ==> (real_lt:real->real->bool)
                      ((real_add:real->real->real) (b:real) (k:real))
                      ((real_abs:real->real)
                      ((real_add:real->real->real) (b:real)
                      ((p:num->real) (n:num)))) [52]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,3,8,10,18,45,51;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "abs (b + p n) = b + p n")),4,3,8,10,18,45,48,52;
                (real_lt:real->real->bool)
                ((real_add:real->real->real) (b:real) (k:real))
                ((real_abs:real->real)
                ((real_add:real->real->real) (b:real)
                ((p:num->real) (n:num)))) [53]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CLAIM (parse_term "-- b < p n")),4,3,8,10,18,43,44;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_abs:real->real) (a:real)) /\
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_add:real->real->real) (b:real) (k:real)) /\
                (real_lt:real->real->bool)
                ((real_add:real->real->real) (b:real) (k:real))
                ((real_abs:real->real)
                ((real_add:real->real->real) (b:real)
                ((p:num->real) (n:num)))) [54]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 3 (REPEAT STRIP_TAC),4,3,8,10,18,19,30,53;
                (real_lt:real->real->bool)
                ((real_div:real->real->real)
                 ((real_abs:real->real) (a:real))
                ((real_abs:real->real)
                ((real_add:real->real->real) (b:real)
                ((p:num->real) (n:num)))))
                ((real_div:real->real->real)
                 ((real_abs:real->real) (a:real))
                ((real_add:real->real->real) (b:real) (k:real))) [55]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_DIV_DENOM_LT),4,3,8,10,18,54;
                (real_le:real->real->bool)
                ((real_sub:real->real->real)
                 ((real_div:real->real->real)
                  ((real_abs:real->real) (a:real))
                 (e:real))
                (b:real))
                (k:real)
                ==> (real_le:real->real->bool)
                    ((real_div:real->real->real)
                     ((real_abs:real->real) (a:real))
                    ((real_add:real->real->real) (b:real) (k:real)))
                    (e:real) [56]
                proof
                  assume (real_le:real->real->bool)
                         ((real_sub:real->real->real)
                          ((real_div:real->real->real)
                           ((real_abs:real->real) (a:real))
                          (e:real))
                         (b:real))
                         (k:real) [57];
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_abs:real->real) (a:real)) /\
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_inv:real->real) (e:real)) [58]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_INV_POS; REAL_ABS_NZ]),4,3,8,10,18,57;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_mul:real->real->real)
                   ((real_abs:real->real) (a:real))
                  ((real_inv:real->real) (e:real))) [59]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_MUL),4,3,8,10,18,57,58;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_div:real->real->real)
                   ((real_abs:real->real) (a:real))
                  (e:real)) [60]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div]),4,3,8,10,18,57,59;
                  (real_lt:real->real->bool) ((real_of_num:num->real)0)
                  ((real_div:real->real->real)
                   ((real_abs:real->real) (a:real))
                  (e:real))
                  ==> (real_le:real->real->bool)
                      ((real_div:real->real->real)
                       ((real_abs:real->real) (a:real))
                      ((real_add:real->real->real) (b:real) (k:real)))
                      (e:real) [61]
                  proof
                    assume (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           ((real_div:real->real->real)
                            ((real_abs:real->real) (a:real))
                           (e:real)) [62];
                    (real_le:real->real->bool)
                    ((real_sub:real->real->real)
                     ((real_div:real->real->real)
                      ((real_abs:real->real) (a:real))
                     (e:real))
                    (b:real))
                    (k:real)
                    ==> (real_le:real->real->bool)
                        ((real_div:real->real->real)
                         ((real_abs:real->real) (a:real))
                        (e:real))
                        ((real_add:real->real->real) (b:real) (k:real)) [63]
                      by MIZ3_HOL_CONTEXT ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] (REAL_ARITH_TAC),4,3,8,10,18,57,62;
                    (real_le:real->real->bool)
                    ((real_div:real->real->real)
                     ((real_abs:real->real) (a:real))
                    (e:real))
                    ((real_add:real->real->real) (b:real) (k:real)) [64]
                      by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 1 (USE_THEN "Z-1" MP_TAC),4,3,8,10,18,57,62,63;
                    (real_le:real->real->bool)
                    ((real_div:real->real->real)
                     ((real_abs:real->real) (a:real))
                    (e:real))
                    ((real_add:real->real->real) (b:real) (k:real))
                    ==> (real_le:real->real->bool)
                        ((real_div:real->real->real)
                         ((real_abs:real->real) (a:real))
                        ((real_add:real->real->real) (b:real) (k:real)))
                        (e:real) [65]
                    proof
                      assume (real_le:real->real->bool)
                             ((real_div:real->real->real)
                              ((real_abs:real->real) (a:real))
                             (e:real))
                             ((real_add:real->real->real) (b:real)
                             (k:real)) [66];
                      (real_le:real->real->bool)
                      ((real_of_num:num->real)1)
                      ((real_sub:real->real->real)
                       ((real_div:real->real->real)
                        ((real_abs:real->real) (a:real))
                       (e:real))
                      (b:real))
                      ==> (real_le:real->real->bool)
                          ((real_div:real->real->real)
                           ((real_abs:real->real) (a:real))
                          ((real_add:real->real->real) (b:real)
                          (k:real)))
                          (e:real) [67]
                      proof
                        assume (real_le:real->real->bool)
                               ((real_of_num:num->real)1)
                               ((real_sub:real->real->real)
                                ((real_div:real->real->real)
                                 ((real_abs:real->real) (a:real))
                                (e:real))
                               (b:real)) [68];
                        (k:real) =
                        (real_sub:real->real->real)
                        ((real_div:real->real->real)
                         ((real_abs:real->real) (a:real))
                        (e:real))
                        (b:real) [69]
                          by MIZ3_HOL_CONTEXT ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""] (ASM_MESON_TAC [real_max]),4,3,8,10,18,57,62,66,68;
                        (real_max:real->real->real)
                        ((real_of_num:num->real)1)
                        ((real_sub:real->real->real)
                         ((real_div:real->real->real)
                          ((real_abs:real->real) (a:real))
                         (e:real))
                        (b:real)) =
                        (real_sub:real->real->real)
                        ((real_div:real->real->real)
                         ((real_abs:real->real) (a:real))
                        (e:real))
                        (b:real) [70]
                          by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (ASM_REWRITE_TAC [real_max]),4,3,8,10,18,57,62,66,68,69;
                        ~((real_abs:real->real) (a:real) =
                          (real_of_num:num->real)0) [71]
                          by MIZ3_HOL_CONTEXT ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""] (ASM_MESON_TAC [REAL_ABS_NZ; REAL_LT_LE]),4,3,8,10,18,57,62,66,68;
                        ~((real_abs:real->real) (a:real) =
                          (real_of_num:num->real)0)
                        ==> (real_le:real->real->bool)
                            ((real_mul:real->real->real)
                             ((real_mul:real->real->real)
                              ((real_abs:real->real) (a:real))
                             ((real_inv:real->real)
                             ((real_abs:real->real) (a:real))))
                            (e:real))
                            (e:real) [72]
                        proof
                          assume ~((real_abs:real->real) (a:real) =
                                   (real_of_num:num->real)0) [73];
                          (real_le:real->real->bool)
                          ((real_mul:real->real->real)
                           ((real_of_num:num->real)1)
                          (e:real))
                          (e:real) [74]
                            by MIZ3_HOL_CONTEXT ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""] (REAL_SIMP_TAC),4,3,8,10,18,57,62,66,68,73;
                        qed
                          by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_MUL_RINV]),4,3,8,10,18,57,62,66,68,73,74;
                        (real_le:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_mul:real->real->real)
                          ((real_abs:real->real) (a:real))
                         ((real_inv:real->real)
                         ((real_abs:real->real) (a:real))))
                        (e:real))
                        (e:real) [75]
                          by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""] 2 (CLAIM (parse_term "~(abs a = &0)")),4,3,8,10,18,57,62,66,68,71,72;
                        (real_le:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_abs:real->real) (a:real))
                        ((real_mul:real->real->real)
                         ((real_inv:real->real)
                         ((real_abs:real->real) (a:real)))
                        (e:real)))
                        (e:real) [76]
                          by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (REWRITE_TAC [REAL_MUL_ASSOC]),4,3,8,10,18,57,62,66,68,75;
                        (real_le:real->real->bool)
                        ((real_mul:real->real->real)
                         ((real_abs:real->real) (a:real))
                        ((real_inv:real->real)
                        ((real_mul:real->real->real)
                         ((real_abs:real->real) (a:real))
                        ((real_inv:real->real) (e:real)))))
                        (e:real) [77]
                          by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (REAL_SIMP_TAC),4,3,8,10,18,57,62,66,68,76;
                        (real_le:real->real->bool)
                        ((real_div:real->real->real)
                         ((real_abs:real->real) (a:real))
                        ((real_div:real->real->real)
                         ((real_abs:real->real) (a:real))
                        (e:real)))
                        (e:real) [78]
                          by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (REWRITE_TAC [real_div]),4,3,8,10,18,57,62,66,68,77;
                        (real_le:real->real->bool)
                        ((real_div:real->real->real)
                         ((real_abs:real->real) (a:real))
                        ((real_add:real->real->real) (b:real)
                        ((real_sub:real->real->real)
                         ((real_div:real->real->real)
                          ((real_abs:real->real) (a:real))
                         (e:real))
                        (b:real))))
                        (e:real) [79]
                          by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "b + a - b = a")]),4,3,8,10,18,57,62,66,68,78;
                        (k:real) =
                        (real_sub:real->real->real)
                        ((real_div:real->real->real)
                         ((real_abs:real->real) (a:real))
                        (e:real))
                        (b:real)
                        ==> (real_le:real->real->bool)
                            ((real_div:real->real->real)
                             ((real_abs:real->real) (a:real))
                            ((real_add:real->real->real) (b:real)
                            (k:real)))
                            (e:real) [80]
                          by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,3,8,10,18,57,62,66,68,79;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""] 2 (CLAIM (parse_term "k = abs a / e - b")),4,3,8,10,18,57,62,66,68,69,80;
                      ~(real_le:real->real->bool)
                       ((real_of_num:num->real)1)
                       ((real_sub:real->real->real)
                        ((real_div:real->real->real)
                         ((real_abs:real->real) (a:real))
                        (e:real))
                       (b:real))
                      ==> (real_le:real->real->bool)
                          ((real_div:real->real->real)
                           ((real_abs:real->real) (a:real))
                          ((real_add:real->real->real) (b:real)
                          (k:real)))
                          (e:real) [81]
                      proof
                        assume ~(real_le:real->real->bool)
                                ((real_of_num:num->real)1)
                                ((real_sub:real->real->real)
                                 ((real_div:real->real->real)
                                  ((real_abs:real->real) (a:real))
                                 (e:real))
                                (b:real)) [82];
                        (real_lt:real->real->bool)
                        ((real_sub:real->real->real)
                         ((real_div:real->real->real)
                          ((real_abs:real->real) (a:real))
                         (e:real))
                        (b:real))
                        ((real_of_num:num->real)1)
                        ==> (real_le:real->real->bool)
                            ((real_div:real->real->real)
                             ((real_abs:real->real) (a:real))
                            ((real_add:real->real->real) (b:real)
                            (k:real)))
                            (e:real) [83]
                        proof
                          assume (real_lt:real->real->bool)
                                 ((real_sub:real->real->real)
                                  ((real_div:real->real->real)
                                   ((real_abs:real->real) (a:real))
                                  (e:real))
                                 (b:real))
                                 ((real_of_num:num->real)1) [84];
                          (k:real) = (real_of_num:num->real)1 [85]
                            by MIZ3_HOL_CONTEXT ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""] (ASM_MESON_TAC ([real_max] @ (!REAL_REWRITES))),4,3,8,10,18,57,62,66,84;
                          (k:real) = (real_of_num:num->real)1
                          ==> (real_le:real->real->bool)
                              ((real_div:real->real->real)
                               ((real_abs:real->real) (a:real))
                              ((real_add:real->real->real) (b:real)
                              (k:real)))
                              (e:real) [86]
                          proof
                            assume (k:real) = (real_of_num:num->real)1 [87];
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((real_add:real->real->real) (b:real)
                            (k:real))
                            ==> (real_le:real->real->bool)
                                ((real_div:real->real->real)
                                 ((real_abs:real->real) (a:real))
                                ((real_add:real->real->real) (b:real)
                                (k:real)))
                                (e:real) [88]
                            proof
                              assume (real_lt:real->real->bool)
                                     ((real_of_num:num->real)0)
                                     ((real_add:real->real->real)
                                      (b:real)
                                     (k:real)) [89];
                              (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_add:real->real->real) (b:real)
                              ((real_of_num:num->real)1))
                              ==> (real_mul:real->real->real)
                                  ((real_inv:real->real)
                                  ((real_add:real->real->real) (b:real)
                                  ((real_of_num:num->real)1)))
                                  ((real_add:real->real->real) (b:real)
                                  ((real_of_num:num->real)1)) =
                                  (real_of_num:num->real)1 [90]
                              proof
                                assume (real_lt:real->real->bool)
                                       ((real_of_num:num->real)0)
                                       ((real_add:real->real->real)
                                        (b:real)
                                       ((real_of_num:num->real)1)) [91];
                              qed
                                by MIZ3_HOL_CONTEXT ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-10"; "Z-9"; "Z-8"; ""] (ASM_MESON_TAC [REAL_MUL_LINV; REAL_LT_LE]),4,3,8,10,18,57,62,66,84,87,91;
                              (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_add:real->real->real) (b:real)
                              (k:real))
                              ==> (real_mul:real->real->real)
                                  ((real_inv:real->real)
                                  ((real_add:real->real->real) (b:real)
                                  ((real_of_num:num->real)1)))
                                  ((real_add:real->real->real) (b:real)
                                  ((real_of_num:num->real)1)) =
                                  (real_of_num:num->real)1 [92]
                                by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-10"; "Z-9"; "Z-8"] 1 (ASM_REWRITE_TAC []),4,3,8,10,18,57,62,66,84,87,90;
                              (real_mul:real->real->real)
                              ((real_inv:real->real)
                              ((real_add:real->real->real) (b:real)
                              ((real_of_num:num->real)1)))
                              ((real_add:real->real->real) (b:real)
                              ((real_of_num:num->real)1)) =
                              (real_of_num:num->real)1 [93]
                                by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; "Z-10"; "Z-9"; "Z-8"; "Z-7"] 1 (POP_ASSUM MP_TAC),4,3,8,10,18,57,62,66,84,87,89,92;
                              (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              (e:real)
                              ==> (real_lt:real->real->bool)
                                  ((real_of_num:num->real)0)
                                  ((real_inv:real->real) (e:real)) [94]
                                by MIZ3_HOL_CONTEXT ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] (MESON_TAC [REAL_INV_POS; REAL_LT_LE]),4,3,8,10,18,57,62,66,84,87,89;
                              (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_inv:real->real) (e:real)) [95]
                                by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (USE_THEN "Z-5" MP_TAC),4,3,8,10,18,57,62,66,84,87,89,94;
                              ~((e:real) = (real_of_num:num->real)0) [96]
                                by MIZ3_HOL_CONTEXT ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_INV_NZ; REAL_LT_LE]),4,3,8,10,18,57,62,66,84,87,89;
                              ~((e:real) = (real_of_num:num->real)0)
                              ==> (real_le:real->real->bool)
                                  ((real_mul:real->real->real)
                                   ((real_inv:real->real) (e:real))
                                  ((real_abs:real->real) (a:real)))
                                  ((real_mul:real->real->real)
                                   ((real_mul:real->real->real)
                                    ((real_inv:real->real) (e:real))
                                   (e:real))
                                  ((real_add:real->real->real) (b:real)
                                  ((real_of_num:num->real)1))) [97]
                              proof
                                assume ~((e:real) =
                                         (real_of_num:num->real)0) [98];
                                (real_le:real->real->bool)
                                ((real_mul:real->real->real)
                                 ((real_inv:real->real) (e:real))
                                ((real_abs:real->real) (a:real)))
                                ((real_add:real->real->real) (b:real)
                                ((real_of_num:num->real)1)) [99]
                                  by MIZ3_HOL_CONTEXT ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] (ASM_MESON_TAC [real_div; REAL_MUL_SYM]),4,3,8,10,18,57,62,66,84,87,89,98;
                                (real_le:real->real->bool)
                                ((real_mul:real->real->real)
                                 ((real_inv:real->real) (e:real))
                                ((real_abs:real->real) (a:real)))
                                ((real_mul:real->real->real)
                                 ((real_of_num:num->real)1)
                                ((real_add:real->real->real) (b:real)
                                ((real_of_num:num->real)1))) [100]
                                  by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (REAL_SIMP_TAC),4,3,8,10,18,57,62,66,84,87,89,98,99;
                              qed
                                by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_MUL_LINV]),4,3,8,10,18,57,62,66,84,87,89,98,100;
                              (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_inv:real->real) (e:real))
                              ((real_abs:real->real) (a:real)))
                              ((real_mul:real->real->real)
                               ((real_mul:real->real->real)
                                ((real_inv:real->real) (e:real))
                               (e:real))
                              ((real_add:real->real->real) (b:real)
                              ((real_of_num:num->real)1))) [101]
                                by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 2 (CLAIM (parse_term "~(e = &0)")),4,3,8,10,18,57,62,66,84,87,89,96,97;
                              (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_inv:real->real) (e:real))
                              ((real_abs:real->real) (a:real)))
                              ((real_mul:real->real->real)
                               ((real_inv:real->real) (e:real))
                              ((real_mul:real->real->real) (e:real)
                              ((real_add:real->real->real) (b:real)
                              ((real_of_num:num->real)1)))) [102]
                                by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_ASSOC]),4,3,8,10,18,57,62,66,84,87,89,101;
                              (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_inv:real->real) (e:real)) /\
                              (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_inv:real->real) (e:real))
                              ((real_abs:real->real) (a:real)))
                              ((real_mul:real->real->real)
                               ((real_inv:real->real) (e:real))
                              ((real_mul:real->real->real) (e:real)
                              ((real_add:real->real->real) (b:real)
                              ((real_of_num:num->real)1)))) [103]
                                by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),4,3,8,10,18,57,62,66,84,87,89,95,102;
                              ?(x:real).
                                  (real_lt:real->real->bool)
                                  ((real_of_num:num->real)0)
                                  (x:real) /\
                                  (real_le:real->real->bool)
                                  ((real_mul:real->real->real) (x:real)
                                  ((real_abs:real->real) (a:real)))
                                  ((real_mul:real->real->real) (x:real)
                                  ((real_mul:real->real->real) (e:real)
                                  ((real_add:real->real->real) (b:real)
                                  ((real_of_num:num->real)1)))) [104]
                                by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "inv e")),4,3,8,10,18,57,62,66,84,87,89,103;
                              (real_le:real->real->bool)
                              ((real_abs:real->real) (a:real))
                              ((real_mul:real->real->real) (e:real)
                              ((real_add:real->real->real) (b:real)
                              ((real_of_num:num->real)1))) [105]
                                by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_LCANCEL_IMP),4,3,8,10,18,57,62,66,84,87,89,104;
                              (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_abs:real->real) (a:real))
                              ((real_of_num:num->real)1))
                              ((real_mul:real->real->real) (e:real)
                              ((real_add:real->real->real) (b:real)
                              ((real_of_num:num->real)1))) [106]
                                by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_RID]),4,3,8,10,18,57,62,66,84,87,89,105;
                              (real_mul:real->real->real)
                              ((real_inv:real->real)
                              ((real_add:real->real->real) (b:real)
                              ((real_of_num:num->real)1)))
                              ((real_add:real->real->real) (b:real)
                              ((real_of_num:num->real)1)) =
                              (real_of_num:num->real)1
                              ==> (real_le:real->real->bool)
                                  ((real_mul:real->real->real)
                                   ((real_abs:real->real) (a:real))
                                  ((real_mul:real->real->real)
                                   ((real_inv:real->real)
                                   ((real_add:real->real->real)
                                    (b:real)
                                   ((real_of_num:num->real)1)))
                                  ((real_add:real->real->real) (b:real)
                                  ((real_of_num:num->real)1))))
                                  ((real_mul:real->real->real) (e:real)
                                  ((real_add:real->real->real) (b:real)
                                  ((real_of_num:num->real)1))) [107]
                                by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),4,3,8,10,18,57,62,66,84,87,89,106;
                              (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_abs:real->real) (a:real))
                              ((real_mul:real->real->real)
                               ((real_inv:real->real)
                               ((real_add:real->real->real) (b:real)
                               ((real_of_num:num->real)1)))
                              ((real_add:real->real->real) (b:real)
                              ((real_of_num:num->real)1))))
                              ((real_mul:real->real->real) (e:real)
                              ((real_add:real->real->real) (b:real)
                              ((real_of_num:num->real)1))) [108]
                                by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 2 (CLAIM (parse_term "inv (b + &1) * (b + &1) = &1")),4,3,8,10,18,57,62,66,84,87,89,93,107;
                              (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_mul:real->real->real)
                                ((real_abs:real->real) (a:real))
                               ((real_inv:real->real)
                               ((real_add:real->real->real) (b:real)
                               ((real_of_num:num->real)1))))
                              ((real_add:real->real->real) (b:real)
                              ((real_of_num:num->real)1)))
                              ((real_mul:real->real->real) (e:real)
                              ((real_add:real->real->real) (b:real)
                              ((real_of_num:num->real)1))) [109]
                                by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_MUL_ASSOC]),4,3,8,10,18,57,62,66,84,87,89,108;
                              (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_div:real->real->real)
                                ((real_abs:real->real) (a:real))
                               ((real_add:real->real->real) (b:real)
                               ((real_of_num:num->real)1)))
                              ((real_add:real->real->real) (b:real)
                              ((real_of_num:num->real)1)))
                              ((real_mul:real->real->real) (e:real)
                              ((real_add:real->real->real) (b:real)
                              ((real_of_num:num->real)1))) [110]
                                by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (REWRITE_TAC [real_div]),4,3,8,10,18,57,62,66,84,87,89,109;
                              (real_lt:real->real->bool)
                              ((real_of_num:num->real)0)
                              ((real_add:real->real->real) (b:real)
                              (k:real)) /\
                              (real_le:real->real->bool)
                              ((real_mul:real->real->real)
                               ((real_div:real->real->real)
                                ((real_abs:real->real) (a:real))
                               ((real_add:real->real->real) (b:real)
                               (k:real)))
                              ((real_add:real->real->real) (b:real)
                              (k:real)))
                              ((real_mul:real->real->real) (e:real)
                              ((real_add:real->real->real) (b:real)
                              (k:real))) [111]
                                by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,8,10,18,57,62,66,84,87,89,110;
                              ?(z:real).
                                  (real_lt:real->real->bool)
                                  ((real_of_num:num->real)0)
                                  (z:real) /\
                                  (real_le:real->real->bool)
                                  ((real_mul:real->real->real)
                                   ((real_div:real->real->real)
                                    ((real_abs:real->real) (a:real))
                                   ((real_add:real->real->real)
                                    (b:real)
                                   (k:real)))
                                  (z:real))
                                  ((real_mul:real->real->real) (e:real)
                                  (z:real)) [112]
                                by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "b + k")),4,3,8,10,18,57,62,66,84,87,89,111;
                            qed
                              by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_RCANCEL_IMP),4,3,8,10,18,57,62,66,84,87,89,112;
                          qed
                            by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""; ""] 2 (CLAIM (parse_term "&0 < b + k")),4,3,8,10,18,57,62,66,84,87,30,88;
                        qed
                          by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""] 2 (CLAIM (parse_term "k = &1")),4,3,8,10,18,57,62,66,84,85,86;
                      qed
                        by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""; ""] 1 (REWRITE_ASSUMS (!REAL_REWRITES)),4,3,8,10,18,57,62,66,82,83;
                    qed
                      by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"; ""] 2 (CASES_ON (parse_term "&1 <= abs a / e - b")),4,3,8,10,18,57,62,66,67,81;
                    (real_le:real->real->bool)
                    ((real_div:real->real->real)
                     ((real_abs:real->real) (a:real))
                    ((real_add:real->real->real) (b:real) (k:real)))
                    (e:real) [113]
                      by MIZ3_HOL_BRANCHES ["Z-6"; "Z-5"; "Z-4"; "Z-3"; "Z-2"; "Z-1"; "Z-0"] 2 (CLAIM (parse_term "abs a / e <= b + k")),4,3,8,10,18,57,62,64,65;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (LABEL_ALL_TAC),4,3,8,10,18,57,62,113;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "&0 < abs a / e")),4,3,8,10,18,57,60,61;
                (real_le:real->real->bool)
                ((real_div:real->real->real)
                 ((real_abs:real->real) (a:real))
                ((real_add:real->real->real) (b:real) (k:real)))
                (e:real) [114]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CLAIM (parse_term "(abs a / e - b) <= k")),4,3,8,10,18,20,56;
                (real_lt:real->real->bool)
                ((real_div:real->real->real)
                 ((real_abs:real->real) (a:real))
                ((real_abs:real->real)
                ((real_add:real->real->real) (b:real)
                ((p:num->real) (n:num)))))
                ((real_div:real->real->real)
                 ((real_abs:real->real) (a:real))
                ((real_add:real->real->real) (b:real) (k:real))) /\
                (real_le:real->real->bool)
                ((real_div:real->real->real)
                 ((real_abs:real->real) (a:real))
                ((real_add:real->real->real) (b:real) (k:real)))
                (e:real) [115]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (STRIP_TAC),4,3,8,10,18,55,114;
                ?(y:real).
                    (real_lt:real->real->bool)
                    ((real_div:real->real->real)
                     ((real_abs:real->real) (a:real))
                    ((real_abs:real->real)
                    ((real_add:real->real->real) (b:real)
                    ((p:num->real) (n:num)))))
                    (y:real) /\
                    (real_le:real->real->bool) (y:real) (e:real) [116]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "abs a / (b + k)")),4,3,8,10,18,115;
                (real_lt:real->real->bool)
                ((real_div:real->real->real)
                 ((real_abs:real->real) (a:real))
                ((real_abs:real->real)
                ((real_add:real->real->real) (b:real)
                ((p:num->real) (n:num)))))
                (e:real) [117]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LTE_TRANS),4,3,8,10,18,116;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ABS_DIV]),4,3,8,10,18,117;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> POP_ASSUM (fun y -> ASSUME_TAC (MATCH_MP y x)))),4,3,8,10,12,16,17;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_ASSUMS ((!REAL_REWRITES) @ (!NUM_REWRITES))),4,3,8,10,12,14,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "N")),4,3,8,10,12,13;
        (?(N:num).
             !(n:num).
                 (N:num) <= (n:num)
                 ==> (real_lt:real->real->bool) (k:real)
                     ((p:num->real) (n:num)))
        ==> (?(N:num).
                 !(n:num).
                     (n:num) >= (N:num)
                     ==> (real_lt:real->real->bool)
                         ((real_abs:real->real)
                         ((real_div:real->real->real) (a:real)
                         ((real_add:real->real->real) (b:real)
                         ((p:num->real) (n:num)))))
                         (e:real)) [118]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),4,3,8,10,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (ISPEC (parse_term "k:real")))),4,3,8,10,118;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ABBREV_TAC (parse_term "k = (max (&1) (abs a / e - b))")),4,3,8,9;
    ?(N:num).
        !(n:num).
            (n:num) >= (N:num)
            ==> (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_div:real->real->real) (a:real)
                ((real_add:real->real->real) (b:real)
                ((p:num->real) (n:num)))))
                (e:real) [119]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CASES_ON (parse_term "a = &0")),4,3,5,7;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REAL_SIMP_TAC),4,3,119;
  !(a:real) (b:real) (p:num->real).
      (!(c:real).
           ?(N:num).
               !(n:num).
                   (N:num) <= (n:num)
                   ==> (real_lt:real->real->bool) (c:real)
                       ((p:num->real) (n:num)))
      ==> (!(e:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (e:real)
               ==> (?(N:num).
                        !(n:num).
                            (n:num) >= (N:num)
                            ==> (real_lt:real->real->bool)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real)
                                 ((real_div:real->real->real) (a:real)
                                 ((real_add:real->real->real) (b:real)
                                 ((p:num->real) (n:num))))
                                ((real_of_num:num->real)0)))
                                (e:real))) [120]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [mono_unbounded_above; SEQ]),120;
|miz}))]);;

(* }}} *)

let SEQ_0_NEG = prove_by_refinement(
  `!p. (\n. p n) --> &0 <=> (\n. -- p n) --> &0`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1582:4:SEQ_0_NEG:0", {miz|!(p:num->real).
    ((\(n:num). (p:num->real) (n:num)) tends_num_real
     (real_of_num:num->real)0) =
    ((\(n:num). (real_neg:real->real) ((p:num->real) (n:num))) tends_num_real
     (real_of_num:num->real)0) [1]
proof
  !(p:num->real).
      (!(e:real).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (e:real)
           ==> (?(N:num).
                    !(n:num).
                        (n:num) >= (N:num)
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real)
                             ((p:num->real) (n:num))
                            ((real_of_num:num->real)0)))
                            (e:real))) =
      (!(e:real).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (e:real)
           ==> (?(N:num).
                    !(n:num).
                        (n:num) >= (N:num)
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real)
                             ((real_neg:real->real)
                             ((p:num->real) (n:num)))
                            ((real_of_num:num->real)0)))
                            (e:real))) [2]
  proof
    let p be num->real;
    !(e:real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
        ==> (!(e:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (e:real)
                 ==> (?(N:num).
                          !(n:num).
                              (n:num) >= (N:num)
                              ==> (real_lt:real->real->bool)
                                  ((real_abs:real->real)
                                  ((real_sub:real->real->real)
                                   ((p:num->real) (n:num))
                                  ((real_of_num:num->real)0)))
                                  (e:real)))
        ==> (?(N:num).
                 !(n:num).
                     (n:num) >= (N:num)
                     ==> (real_lt:real->real->bool)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real)
                          ((real_neg:real->real)
                          ((p:num->real) (n:num)))
                         ((real_of_num:num->real)0)))
                         (e:real)) [3]
    proof
      let e be real;
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real) [4];
      assume !(e:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (e:real)
                 ==> (?(N:num).
                          !(n:num).
                              (n:num) >= (N:num)
                              ==> (real_lt:real->real->bool)
                                  ((real_abs:real->real)
                                  ((real_sub:real->real->real)
                                   ((p:num->real) (n:num))
                                  ((real_of_num:num->real)0)))
                                  (e:real)) [5];
      !(N:num).
          (!(n:num).
               (n:num) >= (N:num)
               ==> (real_lt:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) ((p:num->real) (n:num))
                   ((real_of_num:num->real)0)))
                   (e:real))
          ==> (?(N:num).
                   !(n:num).
                       (n:num) >= (N:num)
                       ==> (real_lt:real->real->bool)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real)
                            ((real_neg:real->real)
                            ((p:num->real) (n:num)))
                           ((real_of_num:num->real)0)))
                           (e:real)) [6]
      proof
        let N be num;
        assume !(n:num).
                   (n:num) >= (N:num)
                   ==> (real_lt:real->real->bool)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real)
                        ((p:num->real) (n:num))
                       ((real_of_num:num->real)0)))
                       (e:real) [7];
        !(n:num).
            (n:num) >= (N:num)
            ==> (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real)
                 ((real_neg:real->real) ((p:num->real) (n:num)))
                ((real_of_num:num->real)0)))
                (e:real) [8]
        proof
          let n be num;
          assume (n:num) >= (N:num) [9];
          (real_lt:real->real->bool)
          ((real_abs:real->real) ((p:num->real) (n:num)))
          (e:real)
          ==> (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_neg:real->real) ((p:num->real) (n:num))))
              (e:real) [10]
          proof
            assume (real_lt:real->real->bool)
                   ((real_abs:real->real) ((p:num->real) (n:num)))
                   (e:real) [11];
          qed
            by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; ""; ""] (ASM_MESON_TAC [REAL_ABS_NEG]),5,4,7,11;
          (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real) ((p:num->real) (n:num))
          ((real_of_num:num->real)0)))
          (e:real)
          ==> (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real)
               ((real_neg:real->real) ((p:num->real) (n:num)))
              ((real_of_num:num->real)0)))
              (e:real) [12]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""] 1 (REAL_SIMP_TAC),5,4,7,10;
        qed
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""; ""] 1 (POP_ASSUM (fun x -> FIRST_ASSUM (fun y -> MP_TAC (MATCH_MP y x)))),5,4,7,9,12;
      qed
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""] 1 (EXISTS_TAC (parse_term "N")),5,4,7,8;
      (?(N:num).
           !(n:num).
               (n:num) >= (N:num)
               ==> (real_lt:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real) ((p:num->real) (n:num))
                   ((real_of_num:num->real)0)))
                   (e:real))
      ==> (?(N:num).
               !(n:num).
                   (n:num) >= (N:num)
                   ==> (real_lt:real->real->bool)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real)
                        ((real_neg:real->real) ((p:num->real) (n:num)))
                       ((real_of_num:num->real)0)))
                       (e:real)) [13]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (STRIP_TAC),5,4,6;
      ?(N:num).
          !(n:num).
              (n:num) >= (N:num)
              ==> (real_lt:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real)
                   ((real_neg:real->real) ((p:num->real) (n:num)))
                  ((real_of_num:num->real)0)))
                  (e:real) [14]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (USE_THEN "Z-0" (fun x -> FIRST_ASSUM (fun y -> MP_TAC (MATCH_MP y x)))),5,4,13;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (LABEL_ALL_TAC),5,4,14;
    (!(e:real).
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
         ==> (?(N:num).
                  !(n:num).
                      (n:num) >= (N:num)
                      ==> (real_lt:real->real->bool)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real)
                           ((p:num->real) (n:num))
                          ((real_of_num:num->real)0)))
                          (e:real)))
    ==> (!(e:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real)
             ==> (?(N:num).
                      !(n:num).
                          (n:num) >= (N:num)
                          ==> (real_lt:real->real->bool)
                              ((real_abs:real->real)
                              ((real_sub:real->real->real)
                               ((real_neg:real->real)
                               ((p:num->real) (n:num)))
                              ((real_of_num:num->real)0)))
                              (e:real))) [15]
      by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),3;
    !(e:real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
        ==> (!(e:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (e:real)
                 ==> (?(N:num).
                          !(n:num).
                              (n:num) >= (N:num)
                              ==> (real_lt:real->real->bool)
                                  ((real_abs:real->real)
                                  ((real_sub:real->real->real)
                                   ((real_neg:real->real)
                                   ((p:num->real) (n:num)))
                                  ((real_of_num:num->real)0)))
                                  (e:real)))
        ==> (?(N:num).
                 !(n:num).
                     (n:num) >= (N:num)
                     ==> (real_lt:real->real->bool)
                         ((real_abs:real->real)
                         ((real_sub:real->real->real)
                          ((p:num->real) (n:num))
                         ((real_of_num:num->real)0)))
                         (e:real)) [16]
    proof
      let e be real;
      assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real) [17];
      assume !(e:real).
                 (real_lt:real->real->bool) ((real_of_num:num->real)0)
                 (e:real)
                 ==> (?(N:num).
                          !(n:num).
                              (n:num) >= (N:num)
                              ==> (real_lt:real->real->bool)
                                  ((real_abs:real->real)
                                  ((real_sub:real->real->real)
                                   ((real_neg:real->real)
                                   ((p:num->real) (n:num)))
                                  ((real_of_num:num->real)0)))
                                  (e:real)) [18];
      !(N:num).
          (!(n:num).
               (n:num) >= (N:num)
               ==> (real_lt:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real)
                    ((real_neg:real->real) ((p:num->real) (n:num)))
                   ((real_of_num:num->real)0)))
                   (e:real))
          ==> (?(N:num).
                   !(n:num).
                       (n:num) >= (N:num)
                       ==> (real_lt:real->real->bool)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real)
                            ((p:num->real) (n:num))
                           ((real_of_num:num->real)0)))
                           (e:real)) [19]
      proof
        let N be num;
        assume !(n:num).
                   (n:num) >= (N:num)
                   ==> (real_lt:real->real->bool)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real)
                        ((real_neg:real->real) ((p:num->real) (n:num)))
                       ((real_of_num:num->real)0)))
                       (e:real) [20];
        !(n:num).
            (n:num) >= (N:num)
            ==> (real_lt:real->real->bool)
                ((real_abs:real->real)
                ((real_sub:real->real->real) ((p:num->real) (n:num))
                ((real_of_num:num->real)0)))
                (e:real) [21]
        proof
          let n be num;
          assume (n:num) >= (N:num) [22];
          (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_neg:real->real) ((p:num->real) (n:num))))
          (e:real)
          ==> (real_lt:real->real->bool)
              ((real_abs:real->real) ((p:num->real) (n:num)))
              (e:real) [23]
          proof
            assume (real_lt:real->real->bool)
                   ((real_abs:real->real)
                   ((real_neg:real->real) ((p:num->real) (n:num))))
                   (e:real) [24];
          qed
            by MIZ3_HOL_CONTEXT ["Z-1"; "Z-0"; ""; ""] (ASM_MESON_TAC [REAL_ABS_NEG]),18,17,20,24;
          (real_lt:real->real->bool)
          ((real_abs:real->real)
          ((real_sub:real->real->real)
           ((real_neg:real->real) ((p:num->real) (n:num)))
          ((real_of_num:num->real)0)))
          (e:real)
          ==> (real_lt:real->real->bool)
              ((real_abs:real->real)
              ((real_sub:real->real->real) ((p:num->real) (n:num))
              ((real_of_num:num->real)0)))
              (e:real) [25]
            by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""] 1 (REAL_SIMP_TAC),18,17,20,23;
        qed
          by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""; ""] 1 (POP_ASSUM (fun x -> FIRST_ASSUM (fun y -> MP_TAC (MATCH_MP y x)))),18,17,20,22,25;
      qed
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"; ""] 1 (EXISTS_TAC (parse_term "N")),18,17,20,21;
      (?(N:num).
           !(n:num).
               (n:num) >= (N:num)
               ==> (real_lt:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real)
                    ((real_neg:real->real) ((p:num->real) (n:num)))
                   ((real_of_num:num->real)0)))
                   (e:real))
      ==> (?(N:num).
               !(n:num).
                   (n:num) >= (N:num)
                   ==> (real_lt:real->real->bool)
                       ((real_abs:real->real)
                       ((real_sub:real->real->real)
                        ((p:num->real) (n:num))
                       ((real_of_num:num->real)0)))
                       (e:real)) [26]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (STRIP_TAC),18,17,19;
      ?(N:num).
          !(n:num).
              (n:num) >= (N:num)
              ==> (real_lt:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real) ((p:num->real) (n:num))
                  ((real_of_num:num->real)0)))
                  (e:real) [27]
        by MIZ3_HOL_BRANCHES ["Z-1"; "Z-0"] 1 (USE_THEN "Z-0" (fun x -> FIRST_ASSUM (fun y -> MP_TAC (MATCH_MP y x)))),18,17,26;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (LABEL_ALL_TAC),18,17,27;
    (!(e:real).
         (real_lt:real->real->bool) ((real_of_num:num->real)0) (e:real)
         ==> (?(N:num).
                  !(n:num).
                      (n:num) >= (N:num)
                      ==> (real_lt:real->real->bool)
                          ((real_abs:real->real)
                          ((real_sub:real->real->real)
                           ((real_neg:real->real)
                           ((p:num->real) (n:num)))
                          ((real_of_num:num->real)0)))
                          (e:real)))
    ==> (!(e:real).
             (real_lt:real->real->bool) ((real_of_num:num->real)0)
             (e:real)
             ==> (?(N:num).
                      !(n:num).
                          (n:num) >= (N:num)
                          ==> (real_lt:real->real->bool)
                              ((real_abs:real->real)
                              ((real_sub:real->real->real)
                               ((p:num->real) (n:num))
                              ((real_of_num:num->real)0)))
                              (e:real))) [28]
      by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),16;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),15,28;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SEQ]),2;
|miz}))]);;
(* }}} *)

let lem = prove_by_refinement(
  `!x y z. --(x / (y + z)) = x / (-- y + -- z)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1611:4:lem:0", {miz|forall x y z. --(x / (y + z)) = x / (--y + --z)
proof
  let x y z be real;
  --(x * inv (y + z)) = x * inv (--y + --z) [sufficient]
  proof
    x * --inv (y + z) = x * inv (--y + --z) [sufficient2] by (REWRITE_TAC [ARITH_RULE (parse_term "-- y + -- z = --(y + z)")] THEN REWRITE_TAC [REAL_INV_NEG]);
  qed by REWRITE_TAC [ARITH_RULE (parse_term "--(x * y) = x * -- y")], sufficient2;
qed by REWRITE_TAC [real_div], sufficient;
|miz}))]);;
(* }}} *)

let MUB_DIV_CONST = prove_by_refinement(
  `!a b p. mono_unbounded_below (\n. p n) ==> (\n. a / (b + p n)) --> &0`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1623:4:MUB_DIV_CONST:0", {miz|forall a b p.
    mono_unbounded_below (\n. p n) ==> (\n. a / (b + p n)) --> &0
proof
  forall a b p.
      mono_unbounded_above (\n. --p n) ==> (\n. a / (b + p n)) --> &0 [sufficient]
  proof
    let a b be real;
    let p be num->real;
    assume mono_unbounded_above (\n. --p n) [hyp];
    (\n. --(a / (b + p n))) --> &0 [sufficient2]
    proof
      (\n. a / (--b + --p n)) --> &0 [sufficient3] by MATCH_MP_TAC MUA_DIV_CONST, hyp;
    qed by REWRITE_TAC [Miz3_import_facts.get "@binding:Rqe/asym.ml:1611:4:lem:0"], sufficient3;
  qed by ONCE_REWRITE_TAC [SEQ_0_NEG], hyp, sufficient2;
qed by REWRITE_TAC [mua_neg2], sufficient;
|miz}))]);;
(* }}} *)

let mono_unbounded = new_definition(
  `mono_unbounded p <=> mono_unbounded_above p \/ mono_unbounded_below p`);;

let MU_DIV_CONST = prove_by_refinement(
  `!a b p. mono_unbounded p ==> (\n. a / (b + p n)) --> &0`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1639:4:MU_DIV_CONST:0", {miz|forall a b p. mono_unbounded p ==> (\n. a / (b + p n)) --> &0
proof
  forall a b p.
      mono_unbounded_above p \/ mono_unbounded_below p
      ==> (\n. a / (b + p n)) --> &0 [sufficient]
  proof
    now [first]
      let a b be real;
      let p be num->real;
      assume mono_unbounded_above p [hyp];
      thus (\n. a / (b + p n)) --> &0
      proof
        mono_unbounded_above (\n. p n) [sufficient2] by (REWRITE_TAC [ETA_AX] THEN POP_ASSUM MATCH_ACCEPT_TAC), hyp;
      qed by MATCH_MP_TAC MUA_DIV_CONST, sufficient2;
    end;
    now [second]
      let a b be real;
      let p be num->real;
      assume mono_unbounded_below p [hyp2];
      thus (\n. a / (b + p n)) --> &0
      proof
        mono_unbounded_below (\n. p n) [sufficient3] by (REWRITE_TAC [ETA_AX] THEN POP_ASSUM MATCH_ACCEPT_TAC), hyp2;
      qed by MATCH_MP_TAC MUB_DIV_CONST, sufficient3;
    end;
  qed by REPEAT STRIP_TAC, first, second;
qed by REWRITE_TAC [mono_unbounded], sufficient;
|miz}))]);;
(* }}} *)

let MUA_MUA = prove_by_refinement(
  `!p q. mono_unbounded_above (\n. p n) /\ mono_unbounded_above (\n. q n) ==>
           mono_unbounded_above (\n. p n * q n)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1654:4:MUA_MUA:0", {miz|!(p:num->real) (q:num->real).
    (mono_unbounded_above:(num->real)->bool)
    (\(n:num). (p:num->real) (n:num)) /\
    (mono_unbounded_above:(num->real)->bool)
    (\(n:num). (q:num->real) (n:num))
    ==> (mono_unbounded_above:(num->real)->bool)
        (\(n:num).
             (real_mul:real->real->real) ((p:num->real) (n:num))
             ((q:num->real) (n:num))) [1]
proof
  !(c:real) (p:num->real) (q:num->real).
      (real_le:real->real->bool) ((real_of_num:num->real)0) (c:real)
      ==> (!(c:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (c:real)
               ==> (?(N:num).
                        !(n:num).
                            (N:num) <= (n:num)
                            ==> (real_lt:real->real->bool) (c:real)
                                ((q:num->real) (n:num))))
      ==> (!(c:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (c:real)
               ==> (?(N:num).
                        !(n:num).
                            (N:num) <= (n:num)
                            ==> (real_lt:real->real->bool) (c:real)
                                ((p:num->real) (n:num))))
      ==> (?(N:num).
               !(n:num).
                   (N:num) <= (n:num)
                   ==> (real_lt:real->real->bool) (c:real)
                       ((real_mul:real->real->real)
                        ((p:num->real) (n:num))
                       ((q:num->real) (n:num)))) [2]
  proof
    let c be real;
    let p q be num->real;
    assume (real_le:real->real->bool) ((real_of_num:num->real)0)
           (c:real) [3];
    assume !(c:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (c:real)
               ==> (?(N:num).
                        !(n:num).
                            (N:num) <= (n:num)
                            ==> (real_lt:real->real->bool) (c:real)
                                ((q:num->real) (n:num))) [4];
    assume !(c:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (c:real)
               ==> (?(N:num).
                        !(n:num).
                            (N:num) <= (n:num)
                            ==> (real_lt:real->real->bool) (c:real)
                                ((p:num->real) (n:num))) [5];
    (real_le:real->real->bool) (c:real) ((real_of_num:num->real)1)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
        ((real_of_num:num->real)1) [6]
    proof
      assume (real_le:real->real->bool) (c:real)
             ((real_of_num:num->real)1) [7];
    qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),5,4,3,7;
    ~(real_le:real->real->bool) (c:real) ((real_of_num:num->real)1)
    ==> (real_le:real->real->bool) ((real_of_num:num->real)0) (c:real) [8]
    proof
      assume ~(real_le:real->real->bool) (c:real)
              ((real_of_num:num->real)1) [9];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),5,4,3,9;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    (if (real_le:real->real->bool) (c:real) ((real_of_num:num->real)1)
     then (real_of_num:num->real)1
     else (c:real)) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),5,4,3,6,8;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_max:real->real->real) (c:real) ((real_of_num:num->real)1)) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [real_max]),5,4,3,10;
    (real_le:real->real->bool) ((real_of_num:num->real)0) (c:real)
    ==> (?(N:num).
             !(n:num).
                 (N:num) <= (n:num)
                 ==> (real_lt:real->real->bool)
                     ((real_max:real->real->real) (c:real)
                     ((real_of_num:num->real)1))
                     ((q:num->real) (n:num)))
    ==> (?(N:num).
             !(n:num).
                 (N:num) <= (n:num)
                 ==> (real_lt:real->real->bool)
                     ((real_max:real->real->real) (c:real)
                     ((real_of_num:num->real)1))
                     ((p:num->real) (n:num)))
    ==> (?(N:num).
             !(n:num).
                 (N:num) <= (n:num)
                 ==> (real_lt:real->real->bool) (c:real)
                     ((real_mul:real->real->real)
                      ((p:num->real) (n:num))
                     ((q:num->real) (n:num)))) [12]
    proof
      assume (real_le:real->real->bool) ((real_of_num:num->real)0)
             (c:real) [13];
      assume ?(N:num).
                 !(n:num).
                     (N:num) <= (n:num)
                     ==> (real_lt:real->real->bool)
                         ((real_max:real->real->real) (c:real)
                         ((real_of_num:num->real)1))
                         ((q:num->real) (n:num)) [14];
      assume ?(N:num).
                 !(n:num).
                     (N:num) <= (n:num)
                     ==> (real_lt:real->real->bool)
                         ((real_max:real->real->real) (c:real)
                         ((real_of_num:num->real)1))
                         ((p:num->real) (n:num)) [15];
      !(N':num) (N:num).
          (!(n:num).
               (N':num) <= (n:num)
               ==> (real_lt:real->real->bool)
                   ((real_max:real->real->real) (c:real)
                   ((real_of_num:num->real)1))
                   ((q:num->real) (n:num)))
          ==> (!(n:num).
                   (N:num) <= (n:num)
                   ==> (real_lt:real->real->bool)
                       ((real_max:real->real->real) (c:real)
                       ((real_of_num:num->real)1))
                       ((p:num->real) (n:num)))
          ==> (?(N:num).
                   !(n:num).
                       (N:num) <= (n:num)
                       ==> (real_lt:real->real->bool) (c:real)
                           ((real_mul:real->real->real)
                            ((p:num->real) (n:num))
                           ((q:num->real) (n:num)))) [16]
      proof
        let N' N be num;
        assume !(n:num).
                   (N':num) <= (n:num)
                   ==> (real_lt:real->real->bool)
                       ((real_max:real->real->real) (c:real)
                       ((real_of_num:num->real)1))
                       ((q:num->real) (n:num)) [17];
        assume !(n:num).
                   (N:num) <= (n:num)
                   ==> (real_lt:real->real->bool)
                       ((real_max:real->real->real) (c:real)
                       ((real_of_num:num->real)1))
                       ((p:num->real) (n:num)) [18];
        !(n:num).
            (nmax:num->num->num) (N:num) (N':num) <= (n:num)
            ==> (real_lt:real->real->bool) (c:real)
                ((real_mul:real->real->real) ((p:num->real) (n:num))
                ((q:num->real) (n:num))) [19]
        proof
          let n be num;
          assume (nmax:num->num->num) (N:num) (N':num) <= (n:num) [20];
          (real_le:real->real->bool)
          ((real_max:real->real->real) (c:real)
          ((real_of_num:num->real)1))
          ((real_max:real->real->real) (c:real)
          ((real_of_num:num->real)1)) [21]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REAL_SIMP_TAC),15,14,13,18,17,20;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)1) [22]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),15,14,13,18,17,20;
          (real_le:real->real->bool) ((real_of_num:num->real)1)
          ((real_max:real->real->real) (c:real)
          ((real_of_num:num->real)1)) [23]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (REAL_SOLVE_TAC),15,14,13,18,17,20;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_max:real->real->real) (c:real)
          ((real_of_num:num->real)1)) /\
          (real_le:real->real->bool)
          ((real_max:real->real->real) (c:real)
          ((real_of_num:num->real)1))
          ((real_max:real->real->real) (c:real)
          ((real_of_num:num->real)1)) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)1) /\
          (real_le:real->real->bool) ((real_of_num:num->real)1)
          ((real_max:real->real->real) (c:real)
          ((real_of_num:num->real)1)) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 4 (REPEAT STRIP_TAC),15,14,13,18,17,20,11,21,22,23;
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_max:real->real->real) (c:real)
           ((real_of_num:num->real)1))
          ((real_of_num:num->real)1))
          ((real_mul:real->real->real)
           ((real_max:real->real->real) (c:real)
           ((real_of_num:num->real)1))
          ((real_max:real->real->real) (c:real)
          ((real_of_num:num->real)1))) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),15,14,13,18,17,20,24;
          (real_le:real->real->bool)
          ((real_max:real->real->real) (c:real)
          ((real_of_num:num->real)1))
          ((real_mul:real->real->real)
           ((real_max:real->real->real) (c:real)
           ((real_of_num:num->real)1))
          ((real_max:real->real->real) (c:real)
          ((real_of_num:num->real)1))) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [GSYM REAL_MUL_RID]))),15,14,13,18,17,20,25;
          (N:num) <= (N':num)
          ==> (N':num) <= (n:num)
          ==> (N:num) <= (n:num) /\ (N':num) <= (n:num) [27]
          proof
            assume (N:num) <= (N':num) [28];
            (N':num) <= (n:num) ==> (N:num) <= (n:num) [29]
            proof
              assume (N':num) <= (n:num) [30];
              (N:num) <= (N':num)
              ==> (N':num) <= (n:num)
              ==> (N:num) <= (n:num) [31]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),15,14,13,18,17;
              (N':num) <= (n:num) ==> (N:num) <= (n:num) [32]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),15,14,13,18,17,28,31;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),15,14,13,18,17,28,30,32;
            (N':num) <= (n:num) ==> (N':num) <= (n:num) [33]
            proof
              assume (N':num) <= (n:num) [34];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (FIRST_ASSUM MATCH_ACCEPT_TAC),15,14,13,18,17,28,34;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),15,14,13,18,17,28,29,33;
          ~((N:num) <= (N':num))
          ==> (N:num) <= (n:num)
          ==> (N:num) <= (n:num) /\ (N':num) <= (n:num) [35]
          proof
            assume ~((N:num) <= (N':num)) [36];
            (N:num) <= (n:num) ==> (N:num) <= (n:num) [37]
            proof
              assume (N:num) <= (n:num) [38];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (FIRST_ASSUM MATCH_ACCEPT_TAC),15,14,13,18,17,36,38;
            (N:num) <= (n:num) ==> (N':num) <= (n:num) [39]
            proof
              assume (N:num) <= (n:num) [40];
              ~((N:num) <= (N':num))
              ==> (N:num) <= (n:num)
              ==> (N':num) <= (n:num) [41]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),15,14,13,18,17;
              (N:num) <= (n:num) ==> (N':num) <= (n:num) [42]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),15,14,13,18,17,36,41;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),15,14,13,18,17,36,40,42;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),15,14,13,18,17,36,37,39;
          (if (N:num) <= (N':num) then (N':num) else (N:num)) <=
          (n:num)
          ==> (N:num) <= (n:num) /\ (N':num) <= (n:num) [43]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),15,14,13,18,17,27,35;
          (nmax:num->num->num) (N:num) (N':num) <= (n:num)
          ==> (N:num) <= (n:num) /\ (N':num) <= (n:num) [44]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [nmax]),15,14,13,18,17,43;
          (N:num) <= (n:num) /\ (N':num) <= (n:num) [45]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),15,14,13,18,17,20,44;
          (N':num) <= (n:num)
          ==> (N:num) <= (n:num)
          ==> (real_lt:real->real->bool)
              ((real_max:real->real->real) (c:real)
              ((real_of_num:num->real)1))
              ((p:num->real) (n:num)) [46]
          proof
            assume (N':num) <= (n:num) [47];
            assume (N:num) <= (n:num) [48];
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),15,14,13,18,17,20,48,47,48;
          (N:num) <= (n:num) /\ (N':num) <= (n:num)
          ==> (real_lt:real->real->bool)
              ((real_max:real->real->real) (c:real)
              ((real_of_num:num->real)1))
              ((p:num->real) (n:num)) [49]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),15,14,13,18,17,20,46;
          (real_lt:real->real->bool)
          ((real_max:real->real->real) (c:real)
          ((real_of_num:num->real)1))
          ((p:num->real) (n:num)) [50]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "N <= n /\\ N' <= (n:num)")),15,14,13,18,17,20,45,49;
          (if (N:num) <= (N':num) then (N':num) else (N:num)) <=
          (n:num)
          ==> (N':num) <= (n:num) [51]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),15,14,13,18,17;
          (nmax:num->num->num) (N:num) (N':num) <= (n:num)
          ==> (N':num) <= (n:num) [52]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [nmax]),15,14,13,18,17,51;
          (N':num) <= (n:num) [53]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),15,14,13,18,17,20,52;
          (real_lt:real->real->bool)
          ((real_max:real->real->real) (c:real)
          ((real_of_num:num->real)1))
          ((q:num->real) (n:num)) [54]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),15,14,13,18,17,20,53;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_max:real->real->real) (c:real)
          ((real_of_num:num->real)1)) /\
          (real_lt:real->real->bool)
          ((real_max:real->real->real) (c:real)
          ((real_of_num:num->real)1))
          ((p:num->real) (n:num)) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_max:real->real->real) (c:real)
          ((real_of_num:num->real)1)) /\
          (real_lt:real->real->bool)
          ((real_max:real->real->real) (c:real)
          ((real_of_num:num->real)1))
          ((q:num->real) (n:num)) [55]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 4 (REPEAT STRIP_TAC),15,14,13,18,17,20,11,50,11,54;
          (real_lt:real->real->bool)
          ((real_mul:real->real->real)
           ((real_max:real->real->real) (c:real)
           ((real_of_num:num->real)1))
          ((real_max:real->real->real) (c:real)
          ((real_of_num:num->real)1)))
          ((real_mul:real->real->real) ((p:num->real) (n:num))
          ((q:num->real) (n:num))) [56]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LT_MUL2),15,14,13,18,17,20,55;
          (real_le:real->real->bool)
          ((real_max:real->real->real) (c:real)
          ((real_of_num:num->real)1))
          ((real_mul:real->real->real)
           ((real_max:real->real->real) (c:real)
           ((real_of_num:num->real)1))
          ((real_max:real->real->real) (c:real)
          ((real_of_num:num->real)1))) /\
          (real_lt:real->real->bool)
          ((real_mul:real->real->real)
           ((real_max:real->real->real) (c:real)
           ((real_of_num:num->real)1))
          ((real_max:real->real->real) (c:real)
          ((real_of_num:num->real)1)))
          ((real_mul:real->real->real) ((p:num->real) (n:num))
          ((q:num->real) (n:num))) [57]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (REPEAT STRIP_TAC),15,14,13,18,17,20,26,56;
          ?(y:real).
              (real_le:real->real->bool)
              ((real_max:real->real->real) (c:real)
              ((real_of_num:num->real)1))
              (y:real) /\
              (real_lt:real->real->bool) (y:real)
              ((real_mul:real->real->real) ((p:num->real) (n:num))
              ((q:num->real) (n:num))) [58]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "max c (&1) * max c (&1)")),15,14,13,18,17,20,57;
          (real_lt:real->real->bool)
          ((real_max:real->real->real) (c:real)
          ((real_of_num:num->real)1))
          ((real_mul:real->real->real) ((p:num->real) (n:num))
          ((q:num->real) (n:num))) [59]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LET_TRANS),15,14,13,18,17,20,58;
          (real_le:real->real->bool) (c:real)
          ((real_max:real->real->real) (c:real)
          ((real_of_num:num->real)1)) /\
          (real_lt:real->real->bool)
          ((real_max:real->real->real) (c:real)
          ((real_of_num:num->real)1))
          ((real_mul:real->real->real) ((p:num->real) (n:num))
          ((q:num->real) (n:num))) [60]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_MAX_MAX]),15,14,13,18,17,20,59;
          ?(y:real).
              (real_le:real->real->bool) (c:real) (y:real) /\
              (real_lt:real->real->bool) (y:real)
              ((real_mul:real->real->real) ((p:num->real) (n:num))
              ((q:num->real) (n:num))) [61]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "max c (&1)")),15,14,13,18,17,20,60;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LET_TRANS),15,14,13,18,17,20,61;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "nmax N N'")),15,14,13,18,17,19;
      (?(N:num).
           !(n:num).
               (N:num) <= (n:num)
               ==> (real_lt:real->real->bool)
                   ((real_max:real->real->real) (c:real)
                   ((real_of_num:num->real)1))
                   ((p:num->real) (n:num)))
      ==> (?(N:num).
               !(n:num).
                   (N:num) <= (n:num)
                   ==> (real_lt:real->real->bool)
                       ((real_max:real->real->real) (c:real)
                       ((real_of_num:num->real)1))
                       ((q:num->real) (n:num)))
      ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
          (c:real)
      ==> (?(N:num).
               !(n:num).
                   (N:num) <= (n:num)
                   ==> (real_lt:real->real->bool) (c:real)
                       ((real_mul:real->real->real)
                        ((p:num->real) (n:num))
                       ((q:num->real) (n:num)))) [62]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),15,14,13,16;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EVERY_ASSUM MP_TAC),15,14,13,62;
    (real_le:real->real->bool) ((real_of_num:num->real)0)
    ((real_max:real->real->real) (c:real) ((real_of_num:num->real)1))
    ==> (?(N:num).
             !(n:num).
                 (N:num) <= (n:num)
                 ==> (real_lt:real->real->bool) (c:real)
                     ((real_mul:real->real->real)
                      ((p:num->real) (n:num))
                     ((q:num->real) (n:num)))) [63]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (fun y ->
     POP_ASSUM
       (fun x -> then_ (RULE_ASSUM_TAC (C MATCH_MP y)) (ASSUME_TAC x)))),5,4,3,12;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CLAIM (parse_term "&0 <= max c (&1)")),5,4,3,11,63;
  !(p:num->real) (q:num->real).
      (!(c:real).
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (c:real)
           ==> (?(N:num).
                    !(n:num).
                        (N:num) <= (n:num)
                        ==> (real_lt:real->real->bool) (c:real)
                            ((p:num->real) (n:num)))) /\
      (!(c:real).
           (real_le:real->real->bool) ((real_of_num:num->real)0)
           (c:real)
           ==> (?(N:num).
                    !(n:num).
                        (N:num) <= (n:num)
                        ==> (real_lt:real->real->bool) (c:real)
                            ((q:num->real) (n:num))))
      ==> (!(c:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (c:real)
               ==> (?(N:num).
                        !(n:num).
                            (N:num) <= (n:num)
                            ==> (real_lt:real->real->bool) (c:real)
                                ((real_mul:real->real->real)
                                 ((p:num->real) (n:num))
                                ((q:num->real) (n:num))))) [64]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [mono_unbounded_above_pos]),64;
|miz}))]);;
(* }}} *)

let MUA_MUB = prove_by_refinement(
  `!p q. mono_unbounded_above (\n. p n) /\ mono_unbounded_below (\n. q n) ==>
           mono_unbounded_below (\n. p n * q n)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1705:4:MUA_MUB:0", {miz|forall p q.
    mono_unbounded_above (\n. p n) /\ mono_unbounded_below (\n. q n)
    ==> mono_unbounded_below (\n. p n * q n)
proof
  forall p q.
      mono_unbounded_above (\n. p n) /\ mono_unbounded_above (\n. --q n)
      ==> mono_unbounded_above (\n. --(p n * q n)) [sufficient]
  proof
    forall p q.
        mono_unbounded_above (\n. p n) /\ mono_unbounded_above (\n. --q n)
        ==> mono_unbounded_above (\n. p n * --q n) [sufficient2]
    proof
      let p q be num->real;
      assume mono_unbounded_above (\n. p n) /\ mono_unbounded_above (\n. --q n) [hyp];
      mono_unbounded_above (\n. p n) [part] by MESON_TAC, hyp;
      mono_unbounded_above (\n. --q n) [part2] by MESON_TAC, hyp;
    qed by MATCH_MP_TAC MUA_MUA, hyp;
  qed by REWRITE_TAC [ARITH_RULE (parse_term "--(x * y) = x * -- y")], sufficient2;
qed by REWRITE_TAC [mua_neg2], sufficient;
|miz}))]);;
(* }}} *)

let MUB_MUA = prove_by_refinement(
  `!p q. mono_unbounded_below (\n. p n) /\ mono_unbounded_above (\n. q n) ==>
           mono_unbounded_below (\n. p n * q n)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1718:4:MUB_MUA:0", {miz|forall p q.
    mono_unbounded_below (\n. p n) /\ mono_unbounded_above (\n. q n)
    ==> mono_unbounded_below (\n. p n * q n)
proof
  forall p q.
      mono_unbounded_above (\n. --p n) /\ mono_unbounded_above (\n. q n)
      ==> mono_unbounded_above (\n. --(p n * q n)) [sufficient]
  proof
    forall p q.
        mono_unbounded_above (\n. --p n) /\ mono_unbounded_above (\n. q n)
        ==> mono_unbounded_above (\n. --p n * q n) [sufficient2]
    proof
      let p q be num->real;
      assume mono_unbounded_above (\n. --p n) /\ mono_unbounded_above (\n. q n) [hyp];
      mono_unbounded_above (\n. --p n) [part] by MESON_TAC, hyp;
      mono_unbounded_above (\n. q n) [part2] by MESON_TAC, hyp;
    qed by MATCH_MP_TAC MUA_MUA, hyp;
  qed by REWRITE_TAC [ARITH_RULE (parse_term "--(x * y) = -- x * y")], sufficient2;
qed by REWRITE_TAC [mua_neg2], sufficient;
|miz}))]);;
(* }}} *)

let MUB_MUB = prove_by_refinement(
  `!p q. mono_unbounded_below (\n. p n) /\ mono_unbounded_below (\n. q n) ==>
           mono_unbounded_above (\n. p n * q n)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1731:4:MUB_MUB:0", {miz|forall p q.
    mono_unbounded_below (\n. p n) /\ mono_unbounded_below (\n. q n)
    ==> mono_unbounded_above (\n. p n * q n)
proof
  forall p q.
      mono_unbounded_above (\n. --p n) /\
      mono_unbounded_above (\n. --q n)
      ==> mono_unbounded_above (\n. p n * q n) [sufficient]
  proof
    forall p q.
        mono_unbounded_above (\n. --p n) /\
        mono_unbounded_above (\n. --q n)
        ==> mono_unbounded_above (\n. --p n * --q n) [sufficient2]
    proof
      let p q be num->real;
      assume mono_unbounded_above (\n. --p n) /\ mono_unbounded_above (\n. --q n) [hyp];
      mono_unbounded_above (\n. --p n) [part] by MESON_TAC, hyp;
      mono_unbounded_above (\n. --q n) [part2] by MESON_TAC, hyp;
    qed by MATCH_MP_TAC MUA_MUA, hyp;
  qed by ONCE_REWRITE_TAC [ARITH_RULE (parse_term "(x * y) = -- x * -- y")], sufficient2;
qed by REWRITE_TAC [mua_neg2], sufficient;
|miz}))]);;
(* }}} *)

let MU_PROD = prove_by_refinement(
  `!p q. mono_unbounded (\n. p n) /\ mono_unbounded (\n. q n) ==> mono_unbounded (\n. p n * q n)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1744:4:MU_PROD:0", {miz|forall p q.
    mono_unbounded (\n. p n) /\ mono_unbounded (\n. q n)
    ==> mono_unbounded (\n. p n * q n) by (REWRITE_TAC [mono_unbounded] THEN ASM_MESON_TAC [MUA_MUA; MUA_MUB; MUB_MUA; MUB_MUB]);
|miz}))]);;
(* }}} *)

let mub_quotient_limit = prove_by_refinement(
 `!k f g. &0 < k /\ (\n. f n / g n) --> k /\ mono_unbounded_below g
    ==> mono_unbounded_below f`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1753:4:mub_quotient_limit:0", {miz|!(k:real) (f:num->real) (g:num->real).
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (k:real) /\
    (\(n:num).
         (real_div:real->real->real) ((f:num->real) (n:num))
         ((g:num->real) (n:num))) tends_num_real
    (k:real) /\
    (mono_unbounded_below:(num->real)->bool) (g:num->real)
    ==> (mono_unbounded_below:(num->real)->bool) (f:num->real) [1]
proof
  !(g:num->real) (f:num->real) (k:real).
      (mono_unbounded_above:(num->real)->bool)
      (\(n:num). (real_neg:real->real) ((g:num->real) (n:num)))
      ==> (\(n:num).
               (real_div:real->real->real) ((f:num->real) (n:num))
               ((g:num->real) (n:num))) tends_num_real
          (k:real)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (k:real)
      ==> (mono_unbounded_above:(num->real)->bool)
          (\(n:num). (real_neg:real->real) ((f:num->real) (n:num))) [2]
  proof
    let g f be num->real;
    let k be real;
    assume (mono_unbounded_above:(num->real)->bool)
           (\(n:num). (real_neg:real->real) ((g:num->real) (n:num))) [3];
    assume (\(n:num).
                (real_div:real->real->real) ((f:num->real) (n:num))
                ((g:num->real) (n:num))) tends_num_real
           (k:real) [4];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (k:real) [5];
    (\(n:num).
         (real_div:real->real->real)
         ((real_neg:real->real) ((f:num->real) (n:num)))
         ((real_neg:real->real) ((g:num->real) (n:num)))) tends_num_real
    (k:real) [6]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_NEG_DIV]),5,4,3,4;
    (\(n:num).
         (real_div:real->real->real)
         ((\(n:num). (real_neg:real->real) ((f:num->real) (n:num)))
         (n:num))
         ((\(n:num). (real_neg:real->real) ((g:num->real) (n:num)))
         (n:num))) tends_num_real
    (k:real) [7]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (BETA_TAC)),5,4,3,6;
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (k:real) /\
    (\(n:num).
         (real_div:real->real->real)
         ((\(n:num). (real_neg:real->real) ((f:num->real) (n:num)))
         (n:num))
         ((\(n:num). (real_neg:real->real) ((g:num->real) (n:num)))
         (n:num))) tends_num_real
    (k:real) /\
    (mono_unbounded_above:(num->real)->bool)
    (\(n:num). (real_neg:real->real) ((g:num->real) (n:num))) [8]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 3 (REPEAT STRIP_TAC)),5,4,3,5,7,3;
    ?(g:num->real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (k:real) /\
        (\(n:num).
             (real_div:real->real->real)
             ((\(n:num). (real_neg:real->real) ((f:num->real) (n:num)))
             (n:num))
             ((g:num->real) (n:num))) tends_num_real
        (k:real) /\
        (mono_unbounded_above:(num->real)->bool) (g:num->real) [9]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "\\n. -- g n"))),5,4,3,8;
    ?(k:real) (g:num->real).
        (real_lt:real->real->bool) ((real_of_num:num->real)0) (k:real) /\
        (\(n:num).
             (real_div:real->real->real)
             ((\(n:num). (real_neg:real->real) ((f:num->real) (n:num)))
             (n:num))
             ((g:num->real) (n:num))) tends_num_real
        (k:real) /\
        (mono_unbounded_above:(num->real)->bool) (g:num->real) [10]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "k"))),5,4,3,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC mua_quotient_limit),5,4,3,10;
  !(k:real) (f:num->real) (g:num->real).
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (k:real) /\
      (\(n:num).
           (real_div:real->real->real) ((f:num->real) (n:num))
           ((g:num->real) (n:num))) tends_num_real
      (k:real) /\
      (mono_unbounded_above:(num->real)->bool)
      (\(n:num). (real_neg:real->real) ((g:num->real) (n:num)))
      ==> (mono_unbounded_above:(num->real)->bool)
          (\(n:num). (real_neg:real->real) ((f:num->real) (n:num))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [mua_neg2]),11;
|miz}))]);;
(* }}} *)

let POLY_UB = prove_by_refinement(
  `!p. nonconstant p ==> mono_unbounded (\n. poly p (&n))`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1772:4:POLY_UB:0", {miz|!(p:(real)list).
    (nonconstant:(real)list->bool) (p:(real)list)
    ==> (mono_unbounded:(num->real)->bool)
        (\(n:num).
             (poly:(real)list->real->real) (p:(real)list)
             ((real_of_num:num->real)(n:num))) [1]
proof
  let p be (real)list;
  (nonconstant:(real)list->bool) (p:(real)list)
  ==> (nonconstant:(real)list->bool) (p:(real)list)
  ==> (mono_unbounded:(num->real)->bool)
      (\(n:num).
           (poly:(real)list->real->real) (p:(real)list)
           ((real_of_num:num->real)(n:num))) [2]
  proof
    assume (nonconstant:(real)list->bool) (p:(real)list) [3];
    (!(x:real). ~((p:(real)list) = [(x:real)]))
    ==> (normal:(real)list->bool) (p:(real)list)
    ==> (mono_unbounded:(num->real)->bool)
        (\(n:num).
             (poly:(real)list->real->real) (p:(real)list)
             ((real_of_num:num->real)(n:num))) [4]
    proof
      assume !(x:real). ~((p:(real)list) = [(x:real)]) [5];
      assume (normal:(real)list->bool) (p:(real)list) [6];
      (\(n:num).
           (real_div:real->real->real)
           ((poly:(real)list->real->real) (p:(real)list)
           ((real_of_num:num->real)(n:num)))
           ((real_mul:real->real->real)
            ((LAST:(real)list->real) (p:(real)list))
           ((real_pow:real->num->real) ((real_of_num:num->real)(n:num))
           ((degree:(real)list->num) (p:(real)list))))) tends_num_real
      (real_of_num:num->real)1
      ==> (mono_unbounded:(num->real)->bool)
          (\(n:num).
               (poly:(real)list->real->real) (p:(real)list)
               ((real_of_num:num->real)(n:num))) [7]
      proof
        assume (\(n:num).
                  (real_div:real->real->real)
                  ((poly:(real)list->real->real) (p:(real)list)
                  ((real_of_num:num->real)(n:num)))
                  ((real_mul:real->real->real)
                   ((LAST:(real)list->real) (p:(real)list))
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)(n:num))
                  ((degree:(real)list->num) (p:(real)list))))) tends_num_real
               (real_of_num:num->real)1 [8];
        (real_lt:real->real->bool)
        ((LAST:(real)list->real) (p:(real)list))
        ((real_of_num:num->real)0)
        ==> (mono_unbounded:(num->real)->bool)
            (\(n:num).
                 (poly:(real)list->real->real) (p:(real)list)
                 ((real_of_num:num->real)(n:num))) [9]
        proof
          assume (real_lt:real->real->bool)
                 ((LAST:(real)list->real) (p:(real)list))
                 ((real_of_num:num->real)0) [10];
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)1) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REAL_ARITH_TAC),3,6,5,8,10;
          (\(n:num).
               (real_div:real->real->real)
               ((\(n:num).
                     (poly:(real)list->real->real) (p:(real)list)
                     ((real_of_num:num->real)(n:num)))
               (n:num))
               ((\(n:num).
                     (real_mul:real->real->real)
                     ((LAST:(real)list->real) (p:(real)list))
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(n:num))
                     ((degree:(real)list->num) (p:(real)list))))
               (n:num))) tends_num_real
          (real_of_num:num->real)1 [12]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (BETA_TAC)),3,6,5,8,10,8;
          0 < (degree:(real)list->num) (p:(real)list) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NONCONSTANT_DEGREE),3,6,5,8,10,3;
          0 < (degree:(real)list->num) (p:(real)list) /\
          (real_lt:real->real->bool)
          ((LAST:(real)list->real) (p:(real)list))
          ((real_of_num:num->real)0) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,5,8,10,13;
          (mono_unbounded_below:(num->real)->bool)
          (\(n:num).
               (real_mul:real->real->real)
               ((LAST:(real)list->real) (p:(real)list))
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               ((degree:(real)list->num) (p:(real)list)))) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC POW_UNBB_CON),3,6,5,8,10,14;
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)1) /\
          (\(n:num).
               (real_div:real->real->real)
               ((\(n:num).
                     (poly:(real)list->real->real) (p:(real)list)
                     ((real_of_num:num->real)(n:num)))
               (n:num))
               ((\(n:num).
                     (real_mul:real->real->real)
                     ((LAST:(real)list->real) (p:(real)list))
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(n:num))
                     ((degree:(real)list->num) (p:(real)list))))
               (n:num))) tends_num_real
          (real_of_num:num->real)1 /\
          (mono_unbounded_below:(num->real)->bool)
          (\(n:num).
               (real_mul:real->real->real)
               ((LAST:(real)list->real) (p:(real)list))
               ((real_pow:real->num->real)
                ((real_of_num:num->real)(n:num))
               ((degree:(real)list->num) (p:(real)list)))) [16]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 3 (REPEAT STRIP_TAC)),3,6,5,8,10,11,12,15;
          ?(g:num->real).
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((real_of_num:num->real)1) /\
              (\(n:num).
                   (real_div:real->real->real)
                   ((\(n:num).
                         (poly:(real)list->real->real) (p:(real)list)
                         ((real_of_num:num->real)(n:num)))
                   (n:num))
                   ((g:num->real) (n:num))) tends_num_real
              (real_of_num:num->real)1 /\
              (mono_unbounded_below:(num->real)->bool) (g:num->real) [17]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(\\n. LAST p * &n pow degree p)"))),3,6,5,8,10,16;
          ?(k:real) (g:num->real).
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              (k:real) /\
              (\(n:num).
                   (real_div:real->real->real)
                   ((\(n:num).
                         (poly:(real)list->real->real) (p:(real)list)
                         ((real_of_num:num->real)(n:num)))
                   (n:num))
                   ((g:num->real) (n:num))) tends_num_real
              (k:real) /\
              (mono_unbounded_below:(num->real)->bool) (g:num->real) [18]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&1"))),3,6,5,8,10,17;
          (mono_unbounded_below:(num->real)->bool)
          (\(n:num).
               (poly:(real)list->real->real) (p:(real)list)
               ((real_of_num:num->real)(n:num))) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC mub_quotient_limit),3,6,5,8,10,18;
          (mono_unbounded_above:(num->real)->bool)
          (\(n:num).
               (poly:(real)list->real->real) (p:(real)list)
               ((real_of_num:num->real)(n:num))) \/
          (mono_unbounded_below:(num->real)->bool)
          (\(n:num).
               (poly:(real)list->real->real) (p:(real)list)
               ((real_of_num:num->real)(n:num))) [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISJ2_TAC),3,6,5,8,10,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [mono_unbounded]),3,6,5,8,10,20;
        ~(real_lt:real->real->bool)
         ((LAST:(real)list->real) (p:(real)list))
         ((real_of_num:num->real)0)
        ==> (mono_unbounded:(num->real)->bool)
            (\(n:num).
                 (poly:(real)list->real->real) (p:(real)list)
                 ((real_of_num:num->real)(n:num))) [21]
        proof
          assume ~(real_lt:real->real->bool)
                  ((LAST:(real)list->real) (p:(real)list))
                  ((real_of_num:num->real)0) [22];
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((LAST:(real)list->real) (p:(real)list))
          ==> (mono_unbounded:(num->real)->bool)
              (\(n:num).
                   (poly:(real)list->real->real) (p:(real)list)
                   ((real_of_num:num->real)(n:num))) [23]
          proof
            assume (real_le:real->real->bool) ((real_of_num:num->real)0)
                   ((LAST:(real)list->real) (p:(real)list)) [24];
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((LAST:(real)list->real) (p:(real)list)) \/
            (real_of_num:num->real)0 =
            (LAST:(real)list->real) (p:(real)list)
            ==> (mono_unbounded:(num->real)->bool)
                (\(n:num).
                     (poly:(real)list->real->real) (p:(real)list)
                     ((real_of_num:num->real)(n:num))) [25]
            proof
              assume (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((LAST:(real)list->real) (p:(real)list)) \/
                     (real_of_num:num->real)0 =
                     (LAST:(real)list->real) (p:(real)list) [26];
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((LAST:(real)list->real) (p:(real)list))
              ==> (mono_unbounded:(num->real)->bool)
                  (\(n:num).
                       (poly:(real)list->real->real) (p:(real)list)
                       ((real_of_num:num->real)(n:num))) [27]
              proof
                assume (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       ((LAST:(real)list->real) (p:(real)list)) [28];
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_of_num:num->real)1) [29]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REAL_ARITH_TAC),3,6,5,8,28;
                (\(n:num).
                     (real_div:real->real->real)
                     ((\(n:num).
                           (poly:(real)list->real->real) (p:(real)list)
                           ((real_of_num:num->real)(n:num)))
                     (n:num))
                     ((\(n:num).
                           (real_mul:real->real->real)
                           ((LAST:(real)list->real) (p:(real)list))
                           ((real_pow:real->num->real)
                            ((real_of_num:num->real)(n:num))
                           ((degree:(real)list->num) (p:(real)list))))
                     (n:num))) tends_num_real
                (real_of_num:num->real)1 [30]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (BETA_TAC)),3,6,5,8,28,8;
                0 < (degree:(real)list->num) (p:(real)list) [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NONCONSTANT_DEGREE),3,6,5,8,28,3;
                0 < (degree:(real)list->num) (p:(real)list) /\
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((LAST:(real)list->real) (p:(real)list)) [32]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,5,8,28,31;
                (mono_unbounded_above:(num->real)->bool)
                (\(n:num).
                     (real_mul:real->real->real)
                     ((LAST:(real)list->real) (p:(real)list))
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(n:num))
                     ((degree:(real)list->num) (p:(real)list)))) [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC POW_UNB_CON),3,6,5,8,28,32;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_of_num:num->real)1) /\
                (\(n:num).
                     (real_div:real->real->real)
                     ((\(n:num).
                           (poly:(real)list->real->real) (p:(real)list)
                           ((real_of_num:num->real)(n:num)))
                     (n:num))
                     ((\(n:num).
                           (real_mul:real->real->real)
                           ((LAST:(real)list->real) (p:(real)list))
                           ((real_pow:real->num->real)
                            ((real_of_num:num->real)(n:num))
                           ((degree:(real)list->num) (p:(real)list))))
                     (n:num))) tends_num_real
                (real_of_num:num->real)1 /\
                (mono_unbounded_above:(num->real)->bool)
                (\(n:num).
                     (real_mul:real->real->real)
                     ((LAST:(real)list->real) (p:(real)list))
                     ((real_pow:real->num->real)
                      ((real_of_num:num->real)(n:num))
                     ((degree:(real)list->num) (p:(real)list)))) [34]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 3 (REPEAT STRIP_TAC)),3,6,5,8,28,29,30,33;
                ?(g:num->real).
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((real_of_num:num->real)1) /\
                    (\(n:num).
                         (real_div:real->real->real)
                         ((\(n:num).
                               (poly:(real)list->real->real)
                               (p:(real)list)
                               ((real_of_num:num->real)(n:num)))
                         (n:num))
                         ((g:num->real) (n:num))) tends_num_real
                    (real_of_num:num->real)1 /\
                    (mono_unbounded_above:(num->real)->bool)
                    (g:num->real) [35]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(\\n. LAST p * &n pow degree p)"))),3,6,5,8,28,34;
                ?(k:real) (g:num->real).
                    (real_lt:real->real->bool)
                    ((real_of_num:num->real)0)
                    (k:real) /\
                    (\(n:num).
                         (real_div:real->real->real)
                         ((\(n:num).
                               (poly:(real)list->real->real)
                               (p:(real)list)
                               ((real_of_num:num->real)(n:num)))
                         (n:num))
                         ((g:num->real) (n:num))) tends_num_real
                    (k:real) /\
                    (mono_unbounded_above:(num->real)->bool)
                    (g:num->real) [36]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&1"))),3,6,5,8,28,35;
                (mono_unbounded_above:(num->real)->bool)
                (\(n:num).
                     (poly:(real)list->real->real) (p:(real)list)
                     ((real_of_num:num->real)(n:num))) [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC mua_quotient_limit),3,6,5,8,28,36;
                (mono_unbounded_above:(num->real)->bool)
                (\(n:num).
                     (poly:(real)list->real->real) (p:(real)list)
                     ((real_of_num:num->real)(n:num))) \/
                (mono_unbounded_below:(num->real)->bool)
                (\(n:num).
                     (poly:(real)list->real->real) (p:(real)list)
                     ((real_of_num:num->real)(n:num))) [38]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISJ1_TAC),3,6,5,8,28,37;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [mono_unbounded]),3,6,5,8,28,38;
              (real_of_num:num->real)0 =
              (LAST:(real)list->real) (p:(real)list)
              ==> (mono_unbounded:(num->real)->bool)
                  (\(n:num).
                       (poly:(real)list->real->real) (p:(real)list)
                       ((real_of_num:num->real)(n:num))) [39]
              proof
                assume (real_of_num:num->real)0 =
                       (LAST:(real)list->real) (p:(real)list) [40];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [NORMAL_LAST_NONZERO]),3,6,5,8,40;
              (real_lt:real->real->bool) ((real_of_num:num->real)0)
              ((LAST:(real)list->real) (p:(real)list)) \/
              (real_of_num:num->real)0 =
              (LAST:(real)list->real) (p:(real)list)
              ==> (mono_unbounded:(num->real)->bool)
                  (\(n:num).
                       (poly:(real)list->real->real) (p:(real)list)
                       ((real_of_num:num->real)(n:num))) [41]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (STRIP_TAC),3,6,5,8,27,39;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM MP_TAC),3,6,5,8,26,41;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_ASSUMS [REAL_LE_LT]),3,6,5,8,24,25;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_ASSUMS (!REAL_REWRITES)),3,6,5,8,22,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CASES_ON (parse_term "LAST p < &0")),3,6,5,8,9,21;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM (fun x -> ASSUME_TAC (MATCH_MP LIM_POLY2 x))),3,6,5,7;
    (normal:(real)list->bool) (p:(real)list) /\
    (!(x:real). ~((p:(real)list) = [(x:real)]))
    ==> (mono_unbounded:(num->real)->bool)
        (\(n:num).
             (poly:(real)list->real->real) (p:(real)list)
             ((real_of_num:num->real)(n:num))) [42]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),3,4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [nonconstant]),3,42;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (fun x -> then_ (ASSUME_TAC x) (MP_TAC x))),2;
|miz}))]);;

(* }}} *)

(* ---------------------------------------------------------------------- *)
(*  A polynomial applied to a negative argument                           *)
(* ---------------------------------------------------------------------- *)

let pneg_aux = new_recursive_definition list_RECURSION
 `(pneg_aux n [] = []) /\
  (pneg_aux n (CONS h t) = CONS (--(&1) pow n * h) (pneg_aux (SUC n) t))`;;

let pneg = new_recursive_definition list_RECURSION
 `(pneg [] = []) /\
  (pneg (CONS h t) = pneg_aux 0 (CONS h t))`;;

let POLY_PNEG_AUX_SUC = prove_by_refinement(
  `!t n. pneg_aux (SUC (SUC n)) t = pneg_aux n t`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1832:4:POLY_PNEG_AUX_SUC:0", {miz|forall t n. pneg_aux (SUC (SUC n)) t = pneg_aux n t
proof
  (forall n. pneg_aux (SUC (SUC n)) [] = pneg_aux n []) [base]
  proof
    let n be num;
  qed by REWRITE_TAC [pneg_aux];
  now [step]
    let h be real;
    let t be (real)list;
    assume forall n. pneg_aux (SUC (SUC n)) t = pneg_aux n t [hyp];
    thus forall n. pneg_aux (SUC (SUC n)) (CONS h t) = pneg_aux n (CONS h t)
    proof
      forall n.
          CONS ((-- &1 * -- &1 * -- &1 pow n) * h)
          (pneg_aux (SUC (SUC (SUC n))) t) =
          CONS (-- &1 pow n * h) (pneg_aux (SUC n) t) [sufficient]
      proof
        forall n.
            CONS (-- &1 pow n * h) (pneg_aux (SUC (SUC (SUC n))) t) =
            CONS (-- &1 pow n * h) (pneg_aux (SUC n) t) [sufficient2]
        proof
          let n be num;
          pneg_aux (SUC (SUC (SUC n))) t = pneg_aux (SUC n) t [sufficient3] by ASM_MESON_TAC [], hyp;
        qed by AP_TERM_TAC, sufficient3;
      qed by REAL_SIMP_TAC, hyp, sufficient2;
    qed by REWRITE_TAC [pneg_aux; pow], sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))]);;
(* }}} *)

let POLY_NEG_NEG = prove_by_refinement(
 `!p. poly_neg (poly_neg p) = p`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1847:4:POLY_NEG_NEG:0", {miz|forall p. neg (neg p) = p
proof
  (neg (neg []) = []) [base] by REWRITE_TAC [poly_neg; poly_cmul];
  now [step]
    let h be real;
    let t be (real)list;
    assume neg (neg t) = t [hyp];
    thus neg (neg (CONS h t)) = CONS h t
    proof
      CONS (-- &1 * -- &1 * h) (-- &1 ## -- &1 ## t) = CONS h t [sufficient]
      proof
        CONS h (-- &1 ## -- &1 ## t) = CONS h t [sufficient2]
        proof
          -- &1 ## -- &1 ## t = t [sufficient3] by ASM_MESON_TAC [poly_neg; poly_cmul], hyp;
        qed by AP_TERM_TAC, sufficient3;
      qed by REAL_SIMP_TAC, hyp, sufficient2;
    qed by REWRITE_TAC [poly_neg; poly_cmul], sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))]);;
(* }}} *)

let POLY_PNEG_NEG = prove_by_refinement(
 `!p n. poly_neg (pneg_aux (SUC n) p) = pneg_aux n p`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1860:4:POLY_PNEG_NEG:0", {miz|forall p n. neg (pneg_aux (SUC n) p) = pneg_aux n p
proof
  (forall n. neg (pneg_aux (SUC n) []) = pneg_aux n []) [base] by ASM_REWRITE_TAC [pneg_aux; poly_neg; poly_cmul];
  now [step]
    let h be real;
    let t be (real)list;
    assume forall n. neg (pneg_aux (SUC n) t) = pneg_aux n t [hyp];
    thus forall n. neg (pneg_aux (SUC n) (CONS h t)) = pneg_aux n (CONS h t)
    proof
      forall n.
          neg (CONS (-- &1 pow SUC n * h) (pneg_aux (SUC (SUC n)) t)) =
          CONS (-- &1 pow n * h) (pneg_aux (SUC n) t) [sufficient]
      proof
        let n be num;
        neg (CONS (-- &1 pow SUC n * h) (pneg_aux n t)) =
        CONS (-- &1 pow n * h) (pneg_aux (SUC n) t) [sufficient2]
        proof
          CONS (-- &1 * -- &1 pow SUC n * h) (-- &1 ## pneg_aux n t) =
          CONS (-- &1 pow n * h) (pneg_aux (SUC n) t) [sufficient3]
          proof
            CONS (-- &1 pow n * h) (-- &1 ## pneg_aux n t) =
            CONS (-- &1 pow n * h) (pneg_aux (SUC n) t) [sufficient4]
            proof
              -- &1 ## pneg_aux n t = pneg_aux (SUC n) t [sufficient5]
              proof
                neg (pneg_aux n t) = pneg_aux (SUC n) t [sufficient6]
                proof
                  neg (pneg_aux n t) = neg (neg (pneg_aux (SUC n) t)) [sufficient7]
                  proof
                    neg (pneg_aux n t) = neg (pneg_aux n t) [sufficient8] by REWRITE_TAC [];
                  qed by POP_ASSUM ((o) ONCE_REWRITE_TAC list), hyp, sufficient8;
                qed by CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [GSYM POLY_NEG_NEG])), hyp, sufficient7;
              qed by REWRITE_TAC [GSYM poly_neg], sufficient6;
            qed by AP_TERM_TAC, sufficient5;
          qed by REAL_SIMP_TAC, hyp, sufficient4;
        qed by REWRITE_TAC [poly_neg; poly_cmul], sufficient3;
      qed by REWRITE_TAC [POLY_PNEG_AUX_SUC], sufficient2;
    qed by REWRITE_TAC [pneg_aux], sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))]);;
(* }}} *)

let POLY_PNEG_AUX = prove_by_refinement(
 `!k p n. EVEN n ==> (poly p (-- k) = poly (pneg_aux n p) k)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1879:4:POLY_PNEG_AUX:0", {miz|!(k:real) (p:(real)list) (n:num).
    (EVEN:num->bool) (n:num)
    ==> (poly:(real)list->real->real) (p:(real)list)
        ((real_neg:real->real) (k:real)) =
        (poly:(real)list->real->real)
        ((pneg_aux:num->(real)list->(real)list) (n:num) (p:(real)list))
        (k:real) [1]
proof
  let k be real;
  !(n:num).
      (EVEN:num->bool) (n:num)
      ==> (poly:(real)list->real->real) []
          ((real_neg:real->real) (k:real)) =
          (poly:(real)list->real->real)
          ((pneg_aux:num->(real)list->(real)list) (n:num) [])
          (k:real) [2]
  proof
    let n be num;
    assume (EVEN:num->bool) (n:num) [3];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [pneg_aux; poly]),3;
  !(h:real) (t:(real)list).
      (!(n:num).
           (EVEN:num->bool) (n:num)
           ==> (poly:(real)list->real->real) (t:(real)list)
               ((real_neg:real->real) (k:real)) =
               (poly:(real)list->real->real)
               ((pneg_aux:num->(real)list->(real)list) (n:num)
               (t:(real)list))
               (k:real))
      ==> (!(n:num).
               (EVEN:num->bool) (n:num)
               ==> (poly:(real)list->real->real)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list))
                   ((real_neg:real->real) (k:real)) =
                   (poly:(real)list->real->real)
                   ((pneg_aux:num->(real)list->(real)list) (n:num)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)))
                   (k:real)) [4]
  proof
    let h be real;
    let t be (real)list;
    assume !(n:num).
               (EVEN:num->bool) (n:num)
               ==> (poly:(real)list->real->real) (t:(real)list)
                   ((real_neg:real->real) (k:real)) =
                   (poly:(real)list->real->real)
                   ((pneg_aux:num->(real)list->(real)list) (n:num)
                   (t:(real)list))
                   (k:real) [5];
    !(n:num).
        (EVEN:num->bool) (n:num)
        ==> (poly:(real)list->real->real)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list))
            ((real_neg:real->real) (k:real)) =
            (poly:(real)list->real->real)
            ((pneg_aux:num->(real)list->(real)list) (n:num)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list)))
            (k:real) [6]
    proof
      let n be num;
      assume (EVEN:num->bool) (n:num) [7];
      (EVEN:num->bool) (n:num)
      ==> (poly:(real)list->real->real) (t:(real)list)
          ((real_neg:real->real) (k:real)) =
          (poly:(real)list->real->real)
          ((pneg_aux:num->(real)list->(real)list) (n:num)
          (t:(real)list))
          (k:real)
      ==> (poly:(real)list->real->real)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
          ((real_neg:real->real) (k:real)) =
          (poly:(real)list->real->real)
          ((pneg_aux:num->(real)list->(real)list) (n:num)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
          (k:real) [8]
      proof
        assume (EVEN:num->bool) (n:num) [9];
        assume (poly:(real)list->real->real) (t:(real)list)
               ((real_neg:real->real) (k:real)) =
               (poly:(real)list->real->real)
               ((pneg_aux:num->(real)list->(real)list) (n:num)
               (t:(real)list))
               (k:real) [10];
        (real_pow:real->num->real) ((real_of_num:num->real)1) (n:num) =
        (real_of_num:num->real)1 [11]
          by MIZ3_HOL_CONTEXT [""; ""] (REAL_SIMP_TAC),10,9;
        (if (EVEN:num->bool) (n:num)
         then (real_pow:real->num->real) ((real_of_num:num->real)1)
              (n:num)
         else (real_neg:real->real)
              ((real_pow:real->num->real) ((real_of_num:num->real)1)
              (n:num))) =
        (real_of_num:num->real)1 [12]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),10,9,11;
        (real_pow:real->num->real)
        ((real_neg:real->real) ((real_of_num:num->real)1))
        (n:num) =
        (real_of_num:num->real)1 [13]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_POW_NEG]),10,9,12;
        (real_mul:real->real->real) ((real_neg:real->real) (k:real))
        ((real_neg:real->real)
        ((poly:(real)list->real->real)
         ((pneg_aux:num->(real)list->(real)list)
          ((SUC:num->num) (n:num))
         (t:(real)list))
        (k:real))) =
        (real_mul:real->real->real) (k:real)
        ((poly:(real)list->real->real)
         ((pneg_aux:num->(real)list->(real)list)
          ((SUC:num->num) (n:num))
         (t:(real)list))
        (k:real)) [14] by MIZ3_HOL_CONTEXT [""; ""] (REAL_SIMP_TAC),10,9;
        (real_mul:real->real->real) ((real_neg:real->real) (k:real))
        ((poly:(real)list->real->real)
         ((poly_neg:(real)list->(real)list)
         ((pneg_aux:num->(real)list->(real)list)
          ((SUC:num->num) (n:num))
         (t:(real)list)))
        (k:real)) =
        (real_mul:real->real->real) (k:real)
        ((poly:(real)list->real->real)
         ((pneg_aux:num->(real)list->(real)list)
          ((SUC:num->num) (n:num))
         (t:(real)list))
        (k:real)) [15]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [POLY_NEG]),10,9,14;
        (real_mul:real->real->real) ((real_neg:real->real) (k:real))
        ((poly:(real)list->real->real)
         ((pneg_aux:num->(real)list->(real)list) (n:num)
         (t:(real)list))
        (k:real)) =
        (real_mul:real->real->real) (k:real)
        ((poly:(real)list->real->real)
         ((pneg_aux:num->(real)list->(real)list)
          ((SUC:num->num) (n:num))
         (t:(real)list))
        (k:real)) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [GSYM POLY_PNEG_NEG]))),10,9,15;
        (real_add:real->real->real) (h:real)
        ((real_mul:real->real->real) ((real_neg:real->real) (k:real))
        ((poly:(real)list->real->real)
         ((pneg_aux:num->(real)list->(real)list) (n:num)
         (t:(real)list))
        (k:real))) =
        (real_add:real->real->real) (h:real)
        ((real_mul:real->real->real) (k:real)
        ((poly:(real)list->real->real)
         ((pneg_aux:num->(real)list->(real)list)
          ((SUC:num->num) (n:num))
         (t:(real)list))
        (k:real))) [17]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (AP_TERM_TAC),10,9,16;
        (real_add:real->real->real) (h:real)
        ((real_mul:real->real->real) ((real_neg:real->real) (k:real))
        ((poly:(real)list->real->real)
         ((pneg_aux:num->(real)list->(real)list) (n:num)
         (t:(real)list))
        (k:real))) =
        (real_add:real->real->real)
        ((real_mul:real->real->real) ((real_of_num:num->real)1)
        (h:real))
        ((real_mul:real->real->real) (k:real)
        ((poly:(real)list->real->real)
         ((pneg_aux:num->(real)list->(real)list)
          ((SUC:num->num) (n:num))
         (t:(real)list))
        (k:real))) [18]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REAL_SIMP_TAC),10,9,17;
        (real_pow:real->num->real)
        ((real_neg:real->real) ((real_of_num:num->real)1))
        (n:num) =
        (real_of_num:num->real)1
        ==> (real_add:real->real->real) (h:real)
            ((real_mul:real->real->real)
             ((real_neg:real->real) (k:real))
            ((poly:(real)list->real->real)
             ((pneg_aux:num->(real)list->(real)list) (n:num)
             (t:(real)list))
            (k:real))) =
            (real_add:real->real->real)
            ((real_mul:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             (n:num))
            (h:real))
            ((real_mul:real->real->real) (k:real)
            ((poly:(real)list->real->real)
             ((pneg_aux:num->(real)list->(real)list)
              ((SUC:num->num) (n:num))
             (t:(real)list))
            (k:real))) [19]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN SUBST1_TAC),10,9,18;
        (real_add:real->real->real) (h:real)
        ((real_mul:real->real->real) ((real_neg:real->real) (k:real))
        ((poly:(real)list->real->real)
         ((pneg_aux:num->(real)list->(real)list) (n:num)
         (t:(real)list))
        (k:real))) =
        (real_add:real->real->real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
         (n:num))
        (h:real))
        ((real_mul:real->real->real) (k:real)
        ((poly:(real)list->real->real)
         ((pneg_aux:num->(real)list->(real)list)
          ((SUC:num->num) (n:num))
         (t:(real)list))
        (k:real))) [20]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (CLAIM (parse_term "-- &1 pow n = &1")),10,9,13,19;
        (real_add:real->real->real) (h:real)
        ((real_mul:real->real->real) ((real_neg:real->real) (k:real))
        ((poly:(real)list->real->real) (t:(real)list)
        ((real_neg:real->real) (k:real)))) =
        (real_add:real->real->real)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
         (n:num))
        (h:real))
        ((real_mul:real->real->real) (k:real)
        ((poly:(real)list->real->real)
         ((pneg_aux:num->(real)list->(real)list)
          ((SUC:num->num) (n:num))
         (t:(real)list))
        (k:real))) [21]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),10,9,20;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [poly; pneg_aux]),10,9,21;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM
  (fun x -> then_ (RULE_ASSUM_TAC (fun y -> MATCH_MP y x)) (ASSUME_TAC x))),5,7,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,4;
|miz}))]);;
(* }}} *)

let POLY_PNEG = prove_by_refinement(
 `!p x. poly p (-- x) = poly (pneg p) x`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1906:4:POLY_PNEG:0", {miz|forall p x. poly p (--x) = poly (pneg p) x
proof
  forall x. poly [] (--x) = poly (pneg []) x [base] by REWRITE_TAC [pneg; poly];
  now [step]
    let h be real;
    let t be (real)list;
    assume forall x. poly t (--x) = poly (pneg t) x [hyp];
    thus forall x. poly (CONS h t) (--x) = poly (pneg (CONS h t)) x
    proof
      forall x. h + --x * poly t (--x) = poly (pneg_aux 0 (CONS h t)) x [sufficient]
      proof
        let x be real;
        poly (pneg_aux 0 (CONS h t)) x = poly (CONS h t) (--x) [first] by ASM_MESON_TAC [POLY_PNEG_AUX; EVEN], hyp;
        poly (pneg_aux 0 (CONS h t)) x = poly (CONS h t) (--x)
        ==> h + --x * poly t (--x) = poly (pneg_aux 0 (CONS h t)) x [second] by (DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [poly]), hyp;
      qed by CLAIM (parse_term "poly (pneg_aux 0 (CONS h t)) x = poly (CONS h t) (--x)"), hyp, first, second;
    qed by REWRITE_TAC [pneg; poly], sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))]);;
(* }}} *)

let DEGREE_0 = prove_by_refinement(
 `degree [] = 0 `,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1921:4:DEGREE_0:0", {miz|degree [] = 0
proof
  PRE (LENGTH (normalize [])) = 0 [sufficient] by (REWRITE_TAC [normalize; LENGTH] THEN ARITH_TAC);
qed by REWRITE_TAC [degree], sufficient;
|miz}))]);;
(* }}} *)

let EVEN_ODD = prove_by_refinement(
 `!x. EVEN (SUC x) = ODD x`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1931:4:EVEN_ODD:0", {miz|forall x. EVEN (SUC x) <=> ODD x by REWRITE_TAC [EVEN; NOT_EVEN];
|miz}))]);;
(* }}} *)

let ODD_EVEN = prove_by_refinement(
 `!x. ODD (SUC x) = EVEN x`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1939:4:ODD_EVEN:0", {miz|forall x. ODD (SUC x) <=> EVEN x by REWRITE_TAC [ODD; NOT_ODD];
|miz}))]);;
(* }}} *)

let PNEG_CONS = prove_by_refinement(
 `!p. pneg (CONS h t) = CONS h (neg (pneg t))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1947:4:PNEG_CONS:0", {miz|parameter h be real;
parameter t be (real)list;
!(p:?182521).
    (pneg:(real)list->(real)list)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
    (CONS:real->(real)list->(real)list) (h:real)
    ((poly_neg:(real)list->(real)list)
    ((pneg:(real)list->(real)list) (t:(real)list))) [1]
proof
  (t:(real)list) = []
  ==> (CONS:real->(real)list->(real)list) (h:real)
      ((poly_neg:(real)list->(real)list)
      ((pneg_aux:num->(real)list->(real)list) 0 (t:(real)list))) =
      (CONS:real->(real)list->(real)list) (h:real)
      ((poly_neg:(real)list->(real)list)
      ((pneg:(real)list->(real)list) (t:(real)list))) [2]
  proof
    assume (t:(real)list) = [] [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [pneg; pneg_aux]),3;
  ~((t:(real)list) = [])
  ==> (CONS:real->(real)list->(real)list) (h:real)
      ((poly_neg:(real)list->(real)list)
      ((pneg_aux:num->(real)list->(real)list) 0 (t:(real)list))) =
      (CONS:real->(real)list->(real)list) (h:real)
      ((poly_neg:(real)list->(real)list)
      ((pneg:(real)list->(real)list) (t:(real)list))) [4]
  proof
    assume ~((t:(real)list) = []) [5];
    (?(h:real) (t':(real)list).
         (t:(real)list) =
         (CONS:real->(real)list->(real)list) (h:real) (t':(real)list))
    ==> (CONS:real->(real)list->(real)list) (h:real)
        ((poly_neg:(real)list->(real)list)
        ((pneg_aux:num->(real)list->(real)list) 0 (t:(real)list))) =
        (CONS:real->(real)list->(real)list) (h:real)
        ((poly_neg:(real)list->(real)list)
        ((pneg:(real)list->(real)list) (t:(real)list))) [6]
    proof
      assume ?(h:real) (t':(real)list).
               (t:(real)list) =
               (CONS:real->(real)list->(real)list) (h:real)
               (t':(real)list) [7];
      !(h':real) (t':(real)list).
          (t:(real)list) =
          (CONS:real->(real)list->(real)list) (h':real) (t':(real)list)
          ==> (CONS:real->(real)list->(real)list) (h:real)
              ((poly_neg:(real)list->(real)list)
              ((pneg_aux:num->(real)list->(real)list) 0 (t:(real)list))) =
              (CONS:real->(real)list->(real)list) (h:real)
              ((poly_neg:(real)list->(real)list)
              ((pneg:(real)list->(real)list) (t:(real)list))) [8]
      proof
        let h' be real;
        let t' be (real)list;
        assume (t:(real)list) =
               (CONS:real->(real)list->(real)list) (h':real)
               (t':(real)list) [9];
        (CONS:real->(real)list->(real)list) (h:real)
        ((poly_neg:(real)list->(real)list)
        ((pneg_aux:num->(real)list->(real)list) 0
        ((CONS:real->(real)list->(real)list) (h':real) (t':(real)list)))) =
        (CONS:real->(real)list->(real)list) (h:real)
        ((poly_neg:(real)list->(real)list)
        ((pneg:(real)list->(real)list)
        ((CONS:real->(real)list->(real)list) (h':real) (t':(real)list)))) [10]
          by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [GSYM pneg]),9;
      qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),9,10;
      (?(h:real) (t':(real)list).
           (t:(real)list) =
           (CONS:real->(real)list->(real)list) (h:real) (t':(real)list))
      ==> (CONS:real->(real)list->(real)list) (h:real)
          ((poly_neg:(real)list->(real)list)
          ((pneg_aux:num->(real)list->(real)list) 0 (t:(real)list))) =
          (CONS:real->(real)list->(real)list) (h:real)
          ((poly_neg:(real)list->(real)list)
          ((pneg:(real)list->(real)list) (t:(real)list))) [11]
        by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),8;
    qed by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),7,11;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_ASSUMS (!LIST_REWRITES)),5,6;
  (CONS:real->(real)list->(real)list) (h:real)
  ((poly_neg:(real)list->(real)list)
  ((pneg_aux:num->(real)list->(real)list) 0 (t:(real)list))) =
  (CONS:real->(real)list->(real)list) (h:real)
  ((poly_neg:(real)list->(real)list)
  ((pneg:(real)list->(real)list) (t:(real)list))) [12]
    by MIZ3_HOL_BRANCHES [] 2 (CASES_ON (parse_term "t = []")),2,4;
  (CONS:real->(real)list->(real)list) (h:real)
  ((poly_neg:(real)list->(real)list)
  ((pneg_aux:num->(real)list->(real)list)
   ((SUC:num->num) ((SUC:num->num) 0))
  (t:(real)list))) =
  (CONS:real->(real)list->(real)list) (h:real)
  ((poly_neg:(real)list->(real)list)
  ((pneg:(real)list->(real)list) (t:(real)list))) [13]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [POLY_PNEG_AUX_SUC]),12;
  (CONS:real->(real)list->(real)list) (h:real)
  ((pneg_aux:num->(real)list->(real)list) ((SUC:num->num) 0)
  (t:(real)list)) =
  (CONS:real->(real)list->(real)list) (h:real)
  ((poly_neg:(real)list->(real)list)
  ((pneg:(real)list->(real)list) (t:(real)list))) [14]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [GSYM POLY_PNEG_NEG]),13;
  (CONS:real->(real)list->(real)list)
  ((real_mul:real->real->real)
   ((real_pow:real->num->real)
    ((real_neg:real->real) ((real_of_num:num->real)1))
   0)
  (h:real))
  ((pneg_aux:num->(real)list->(real)list) ((SUC:num->num) 0)
  (t:(real)list)) =
  (CONS:real->(real)list->(real)list) (h:real)
  ((poly_neg:(real)list->(real)list)
  ((pneg:(real)list->(real)list) (t:(real)list))) [15]
    by MIZ3_HOL_BRANCHES [] 1 (REAL_SIMP_TAC),14;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [pneg; pneg_aux]),15;
|miz}))]);;
(* }}} *)

let PNEG_NIL = prove_by_refinement(
 `!p. (pneg p = []) <=> (p = [])`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1964:4:PNEG_NIL:0", {miz|(forall p. pneg p = [] <=> p = [])
proof
  pneg ([] :(real)list) = ([] :(real)list) <=>
  ([] :(real)list) = ([] :(real)list) [base] by MESON_TAC [pneg; NOT_CONS_NIL; pneg_aux];
  now [step]
    let h be real;
    let t be (real)list;
    assume (pneg t = [] <=> t = []) [hyp];
    thus (pneg (CONS h t) = [] <=> CONS h t = []) by MESON_TAC [pneg; NOT_CONS_NIL; pneg_aux], hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))]);;
(* }}} *)

let PNEG_AUX_NIL = prove_by_refinement(
 `!p n. (pneg_aux n p = []) <=> (p = [])`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1973:4:PNEG_AUX_NIL:0", {miz|(forall p n. pneg_aux n p = [] <=> p = [])
proof
  forall n.
      pneg_aux n ([] :(real)list) = ([] :(real)list) <=>
      ([] :(real)list) = ([] :(real)list) [base] by MESON_TAC [pneg; NOT_CONS_NIL; pneg_aux];
  now [step]
    let h be real;
    let t be (real)list;
    assume (forall n. pneg_aux n t = [] <=> t = []) [hyp];
    thus (forall n. pneg_aux n (CONS h t) = [] <=> CONS h t = []) by MESON_TAC [pneg; NOT_CONS_NIL; pneg_aux], hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))]);;
(* }}} *)

let POLY_CMUL_NIL = prove_by_refinement(
 `!p. (c ## p = []) <=> (p = [])`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1982:4:POLY_CMUL_NIL:0", {miz|parameter c be real;
(forall p. c ## p = [] <=> p = [])
proof
  c ## ([] :(real)list) = ([] :(real)list) <=>
  ([] :(real)list) = ([] :(real)list) [base] by MESON_TAC [poly_cmul; NOT_CONS_NIL; pneg_aux];
  now [step]
    let h be real;
    let t be (real)list;
    assume (c ## t = [] <=> t = []) [hyp];
    thus (c ## CONS h t = [] <=> CONS h t = []) by MESON_TAC [poly_cmul; NOT_CONS_NIL; pneg_aux], hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))]);;
(* }}} *)

let POLY_NEG_NIL = prove_by_refinement(
 `!p. (poly_neg p = []) <=> (p = [])`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:1991:4:POLY_NEG_NIL:0", {miz|(forall p. neg p = [] <=> p = [])
proof
  neg ([] :(real)list) = ([] :(real)list) <=>
  ([] :(real)list) = ([] :(real)list) [base] by MESON_TAC [poly_neg; poly_cmul; NOT_CONS_NIL];
  now [step]
    let h be real;
    let t be (real)list;
    assume (neg t = [] <=> t = []) [hyp];
    thus (neg (CONS h t) = [] <=> CONS h t = []) by MESON_TAC [poly_neg; poly_cmul; NOT_CONS_NIL], hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))]);;
(* }}} *)

let NEG_LAST = prove_by_refinement(
 `!p. ~(p = []) ==> (LAST (neg p) = -- LAST p)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:2000:4:NEG_LAST:0", {miz|!(p:(real)list).
    ~((p:(real)list) = [])
    ==> (LAST:(real)list->real)
        ((poly_neg:(real)list->(real)list) (p:(real)list)) =
        (real_neg:real->real) ((LAST:(real)list->real) (p:(real)list)) [1]
proof
  ((((==>) :bool->bool->bool)
    (((~) :bool->bool)
     ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
      (NIL :(real)list))))
   ((((=) :real->real->bool)
     ((LAST :(real)list->real)
      ((poly_neg :(real)list->(real)list) (NIL :(real)list))))
    ((real_neg :real->real)
     ((LAST :(real)list->real) (NIL :(real)list))))) [2]
    by REWRITE_TAC [];
  !(h:real) (t:(real)list).
      (~((t:(real)list) = [])
       ==> (LAST:(real)list->real)
           ((poly_neg:(real)list->(real)list) (t:(real)list)) =
           (real_neg:real->real)
           ((LAST:(real)list->real) (t:(real)list)))
      ==> ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
            [])
      ==> (LAST:(real)list->real)
          ((poly_neg:(real)list->(real)list)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
          (real_neg:real->real)
          ((LAST:(real)list->real)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume ~((t:(real)list) = [])
           ==> (LAST:(real)list->real)
               ((poly_neg:(real)list->(real)list) (t:(real)list)) =
               (real_neg:real->real)
               ((LAST:(real)list->real) (t:(real)list)) [4];
    (t:(real)list) = []
    ==> (LAST:(real)list->real)
        ((poly_neg:(real)list->(real)list)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
        (real_neg:real->real)
        ((LAST:(real)list->real)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) [5]
    proof
      assume (t:(real)list) = [] [6];
      (real_mul:real->real->real)
      ((real_neg:real->real) ((real_of_num:num->real)1))
      (h:real) =
      (real_neg:real->real) (h:real) [7]
        by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),4,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [poly_neg; poly_cmul; LAST]),4,6,7;
    ~((t:(real)list) = [])
    ==> (LAST:(real)list->real)
        ((poly_neg:(real)list->(real)list)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
        (real_neg:real->real)
        ((LAST:(real)list->real)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) [8]
    proof
      assume ~((t:(real)list) = []) [9];
      ~((t:(real)list) = [])
      ==> (LAST:(real)list->real)
          ((poly_neg:(real)list->(real)list) (t:(real)list)) =
          (real_neg:real->real)
          ((LAST:(real)list->real) (t:(real)list))
      ==> (LAST:(real)list->real)
          ((poly_neg:(real)list->(real)list)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
          (real_neg:real->real)
          ((LAST:(real)list->real)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) [10]
      proof
        assume ~((t:(real)list) = []) [11];
        assume (LAST:(real)list->real)
               ((poly_neg:(real)list->(real)list) (t:(real)list)) =
               (real_neg:real->real)
               ((LAST:(real)list->real) (t:(real)list)) [12];
        ~((poly_cmul:real->(real)list->(real)list)
          ((real_neg:real->real) ((real_of_num:num->real)1))
          (t:(real)list) =
          []) [13]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [POLY_CMUL_NIL]),12,11;
        ~((poly_cmul:real->(real)list->(real)list)
          ((real_neg:real->real) ((real_of_num:num->real)1))
          (t:(real)list) =
          [])
        ==> (LAST:(real)list->real)
            ((CONS:real->(real)list->(real)list)
             ((real_mul:real->real->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             (h:real))
            ((poly_cmul:real->(real)list->(real)list)
             ((real_neg:real->real) ((real_of_num:num->real)1))
            (t:(real)list))) =
            (real_neg:real->real)
            ((LAST:(real)list->real) (t:(real)list)) [14]
        proof
          assume ~((poly_cmul:real->(real)list->(real)list)
                 ((real_neg:real->real) ((real_of_num:num->real)1))
                 (t:(real)list) =
                 []) [15];
          (LAST:(real)list->real)
          ((poly_cmul:real->(real)list->(real)list)
           ((real_neg:real->real) ((real_of_num:num->real)1))
          (t:(real)list)) =
          (real_neg:real->real)
          ((LAST:(real)list->real) (t:(real)list)) [16]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [poly_neg]),12,11,15;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [LAST_CONS]),12,11,15,16;
        (LAST:(real)list->real)
        ((CONS:real->(real)list->(real)list)
         ((real_mul:real->real->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
         (h:real))
        ((poly_cmul:real->(real)list->(real)list)
         ((real_neg:real->real) ((real_of_num:num->real)1))
        (t:(real)list))) =
        (real_neg:real->real) ((LAST:(real)list->real) (t:(real)list)) [17]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (CLAIM (parse_term "~(-- &1 ## t = [])")),12,11,13,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [LAST_CONS; poly_neg; poly_cmul]),12,11,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM (fun x -> then_ (REWRITE_ASSUMS [x]) (ASSUME_TAC x))),4,9,10;
    (LAST:(real)list->real)
    ((poly_neg:(real)list->(real)list)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
    (real_neg:real->real)
    ((LAST:(real)list->real)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) [18]
      by MIZ3_HOL_BRANCHES [""] 2 (CASES_ON (parse_term "t = []")),4,5,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN IGNORE),4,18;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}))]);;
(* }}} *)

let POLY_PNEG_LAST = prove_by_refinement(
 `!p. normal p ==>
      (EVEN (degree p) ==> (LAST p = LAST (pneg p))) /\
      (ODD (degree p) ==> (LAST p = -- LAST (pneg p)))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:2020:4:POLY_PNEG_LAST:0", {miz|!(p:(real)list).
    (normal:(real)list->bool) (p:(real)list)
    ==> ((EVEN:num->bool) ((degree:(real)list->num) (p:(real)list))
         ==> (LAST:(real)list->real) (p:(real)list) =
             (LAST:(real)list->real)
             ((pneg:(real)list->(real)list) (p:(real)list))) /\
        ((ODD:num->bool) ((degree:(real)list->num) (p:(real)list))
         ==> (LAST:(real)list->real) (p:(real)list) =
             (real_neg:real->real)
             ((LAST:(real)list->real)
             ((pneg:(real)list->(real)list) (p:(real)list)))) [1]
proof
  (normal:(real)list->bool) []
  ==> ((EVEN:num->bool) ((degree:(real)list->num) [])
       ==> (LAST:(real)list->real) [] =
           (LAST:(real)list->real) ((pneg:(real)list->(real)list) [])) /\
      ((ODD:num->bool) ((degree:(real)list->num) [])
       ==> (LAST:(real)list->real) [] =
           (real_neg:real->real)
           ((LAST:(real)list->real) ((pneg:(real)list->(real)list) []))) [2]
    by REWRITE_TAC [normal];
  !(h:real) (t:(real)list).
      ((normal:(real)list->bool) (t:(real)list)
       ==> ((EVEN:num->bool) ((degree:(real)list->num) (t:(real)list))
            ==> (LAST:(real)list->real) (t:(real)list) =
                (LAST:(real)list->real)
                ((pneg:(real)list->(real)list) (t:(real)list))) /\
           ((ODD:num->bool) ((degree:(real)list->num) (t:(real)list))
            ==> (LAST:(real)list->real) (t:(real)list) =
                (real_neg:real->real)
                ((LAST:(real)list->real)
                ((pneg:(real)list->(real)list) (t:(real)list)))))
      ==> (normal:(real)list->bool)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
      ==> ((EVEN:num->bool)
           ((degree:(real)list->num)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list)))
           ==> (LAST:(real)list->real)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)) =
               (LAST:(real)list->real)
               ((pneg:(real)list->(real)list)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)))) /\
          ((ODD:num->bool)
           ((degree:(real)list->num)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list)))
           ==> (LAST:(real)list->real)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)) =
               (real_neg:real->real)
               ((LAST:(real)list->real)
               ((pneg:(real)list->(real)list)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume (normal:(real)list->bool) (t:(real)list)
           ==> ((EVEN:num->bool)
                ((degree:(real)list->num) (t:(real)list))
                ==> (LAST:(real)list->real) (t:(real)list) =
                    (LAST:(real)list->real)
                    ((pneg:(real)list->(real)list) (t:(real)list))) /\
               ((ODD:num->bool)
                ((degree:(real)list->num) (t:(real)list))
                ==> (LAST:(real)list->real) (t:(real)list) =
                    (real_neg:real->real)
                    ((LAST:(real)list->real)
                    ((pneg:(real)list->(real)list) (t:(real)list)))) [4];
    (normal:(real)list->bool)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
    ==> ((EVEN:num->bool)
         ((degree:(real)list->num)
         ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
         ==> (LAST:(real)list->real)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)) =
             (LAST:(real)list->real)
             ((pneg:(real)list->(real)list)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)))) /\
        ((ODD:num->bool)
         ((degree:(real)list->num)
         ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
         ==> (LAST:(real)list->real)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)) =
             (real_neg:real->real)
             ((LAST:(real)list->real)
             ((pneg:(real)list->(real)list)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list))))) [5]
    proof
      assume (normal:(real)list->bool)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)) [6];
      (t:(real)list) = []
      ==> ((EVEN:num->bool)
           ((degree:(real)list->num)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list)))
           ==> (LAST:(real)list->real)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)) =
               (LAST:(real)list->real)
               ((pneg:(real)list->(real)list)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)))) /\
          ((ODD:num->bool)
           ((degree:(real)list->num)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list)))
           ==> (LAST:(real)list->real)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)) =
               (real_neg:real->real)
               ((LAST:(real)list->real)
               ((pneg:(real)list->(real)list)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))))) [7]
      proof
        assume (t:(real)list) = [] [8];
        (ODD:num->bool) ((degree:(real)list->num) [(h:real)])
        ==> (h:real) = (real_neg:real->real) (h:real) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [DEGREE_SING; EVEN; NOT_EVEN]),4,6,8;
        ((EVEN:num->bool) ((degree:(real)list->num) [(h:real)])
         ==> (h:real) =
             (real_mul:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             0)
             (h:real)) /\
        ((ODD:num->bool) ((degree:(real)list->num) [(h:real)])
         ==> (h:real) =
             (real_neg:real->real)
             ((real_mul:real->real->real)
              ((real_pow:real->num->real)
               ((real_neg:real->real) ((real_of_num:num->real)1))
              0)
             (h:real))) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REAL_SIMP_TAC),4,6,8,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [LAST; pneg; pneg_aux]),4,6,8,10;
      ~((t:(real)list) = [])
      ==> ((EVEN:num->bool)
           ((degree:(real)list->num)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list)))
           ==> (LAST:(real)list->real)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)) =
               (LAST:(real)list->real)
               ((pneg:(real)list->(real)list)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)))) /\
          ((ODD:num->bool)
           ((degree:(real)list->num)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list)))
           ==> (LAST:(real)list->real)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)) =
               (real_neg:real->real)
               ((LAST:(real)list->real)
               ((pneg:(real)list->(real)list)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list))))) [11]
      proof
        assume ~((t:(real)list) = []) [12];
        ?(h:real).
            ~((t:(real)list) = []) /\
            (normal:(real)list->bool)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list)) [13]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),4,6,12;
        (normal:(real)list->bool) (t:(real)list) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC NORMAL_TAIL),4,6,12,13;
        (normal:(real)list->bool) (t:(real)list)
        ==> ~((t:(real)list) = [])
        ==> (normal:(real)list->bool)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list))
        ==> ((EVEN:num->bool) ((degree:(real)list->num) (t:(real)list))
             ==> (LAST:(real)list->real) (t:(real)list) =
                 (LAST:(real)list->real)
                 ((pneg:(real)list->(real)list) (t:(real)list))) /\
            ((ODD:num->bool) ((degree:(real)list->num) (t:(real)list))
             ==> (LAST:(real)list->real) (t:(real)list) =
                 (real_neg:real->real)
                 ((LAST:(real)list->real)
                 ((pneg:(real)list->(real)list) (t:(real)list))))
        ==> ((EVEN:num->bool)
             ((degree:(real)list->num)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)))
             ==> (LAST:(real)list->real)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list)) =
                 (LAST:(real)list->real)
                 ((pneg:(real)list->(real)list)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list)))) /\
            ((ODD:num->bool)
             ((degree:(real)list->num)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)))
             ==> (LAST:(real)list->real)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list)) =
                 (real_neg:real->real)
                 ((LAST:(real)list->real)
                 ((pneg:(real)list->(real)list)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list))))) [15]
        proof
          assume (normal:(real)list->bool) (t:(real)list) [16];
          assume ~((t:(real)list) = []) [17];
          assume (normal:(real)list->bool)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list)) [18];
          assume ((EVEN:num->bool)
                  ((degree:(real)list->num) (t:(real)list))
                  ==> (LAST:(real)list->real) (t:(real)list) =
                      (LAST:(real)list->real)
                      ((pneg:(real)list->(real)list) (t:(real)list))) /\
                 ((ODD:num->bool)
                  ((degree:(real)list->num) (t:(real)list))
                  ==> (LAST:(real)list->real) (t:(real)list) =
                      (real_neg:real->real)
                      ((LAST:(real)list->real)
                      ((pneg:(real)list->(real)list) (t:(real)list)))) [19];
          (EVEN:num->bool)
          ((degree:(real)list->num)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
          ==> (LAST:(real)list->real)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list)) =
              (LAST:(real)list->real)
              ((pneg:(real)list->(real)list)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list))) [20]
          proof
            assume (EVEN:num->bool)
                   ((degree:(real)list->num)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list))) [21];
            (EVEN:num->bool)
            ((SUC:num->num) ((degree:(real)list->num) (t:(real)list))) [22]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [DEGREE_CONS; ADD1; ADD_SYM]),19,18,17,16,21;
            (ODD:num->bool) ((degree:(real)list->num) (t:(real)list)) [23]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_EQ_MP_TAC EVEN_ODD),19,18,17,16,21,22;
            (ODD:num->bool) ((degree:(real)list->num) (t:(real)list))
            ==> (EVEN:num->bool)
                ((degree:(real)list->num)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list)))
            ==> (normal:(real)list->bool) (t:(real)list)
            ==> ~((t:(real)list) = [])
            ==> (normal:(real)list->bool)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list))
            ==> ((EVEN:num->bool)
                 ((degree:(real)list->num) (t:(real)list))
                 ==> (LAST:(real)list->real) (t:(real)list) =
                     (LAST:(real)list->real)
                     ((pneg:(real)list->(real)list) (t:(real)list))) /\
                (LAST:(real)list->real) (t:(real)list) =
                (real_neg:real->real)
                ((LAST:(real)list->real)
                ((pneg:(real)list->(real)list) (t:(real)list)))
            ==> (LAST:(real)list->real)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list)) =
                (LAST:(real)list->real)
                ((pneg:(real)list->(real)list)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list))) [24]
            proof
              assume (ODD:num->bool)
                     ((degree:(real)list->num) (t:(real)list)) [25];
              assume (EVEN:num->bool)
                     ((degree:(real)list->num)
                     ((CONS:real->(real)list->(real)list) (h:real)
                     (t:(real)list))) [26];
              assume (normal:(real)list->bool) (t:(real)list) [27];
              assume ~((t:(real)list) = []) [28];
              assume (normal:(real)list->bool)
                     ((CONS:real->(real)list->(real)list) (h:real)
                     (t:(real)list)) [29];
              assume ((EVEN:num->bool)
                      ((degree:(real)list->num) (t:(real)list))
                      ==> (LAST:(real)list->real) (t:(real)list) =
                          (LAST:(real)list->real)
                          ((pneg:(real)list->(real)list)
                          (t:(real)list))) /\
                     (LAST:(real)list->real) (t:(real)list) =
                     (real_neg:real->real)
                     ((LAST:(real)list->real)
                     ((pneg:(real)list->(real)list) (t:(real)list))) [30];
              ~((poly_neg:(real)list->(real)list)
                ((pneg:(real)list->(real)list) (t:(real)list)) =
                []) [31]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [POLY_NEG_NIL; PNEG_NIL]),30,29,28,27,26,25;
              ~((poly_neg:(real)list->(real)list)
                ((pneg:(real)list->(real)list) (t:(real)list)) =
                [])
              ==> (real_neg:real->real)
                  ((LAST:(real)list->real)
                  ((pneg:(real)list->(real)list) (t:(real)list))) =
                  (LAST:(real)list->real)
                  ((CONS:real->(real)list->(real)list) (h:real)
                  ((poly_neg:(real)list->(real)list)
                  ((pneg:(real)list->(real)list) (t:(real)list)))) [32]
              proof
                assume ~((poly_neg:(real)list->(real)list)
                         ((pneg:(real)list->(real)list) (t:(real)list)) =
                         []) [33];
                (real_neg:real->real)
                ((LAST:(real)list->real)
                ((pneg:(real)list->(real)list) (t:(real)list))) =
                (LAST:(real)list->real)
                ((poly_neg:(real)list->(real)list)
                ((pneg:(real)list->(real)list) (t:(real)list))) [34]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NEG_LAST; PNEG_NIL]),30,29,28,27,26,25,33;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LAST_CONS]),30,29,28,27,26,25,33,34;
              (real_neg:real->real)
              ((LAST:(real)list->real)
              ((pneg:(real)list->(real)list) (t:(real)list))) =
              (LAST:(real)list->real)
              ((CONS:real->(real)list->(real)list) (h:real)
              ((poly_neg:(real)list->(real)list)
              ((pneg:(real)list->(real)list) (t:(real)list)))) [35]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "~(neg (pneg t) = [])")),30,29,28,27,26,25,31,32;
              (real_neg:real->real)
              ((LAST:(real)list->real)
              ((pneg:(real)list->(real)list) (t:(real)list))) =
              (LAST:(real)list->real)
              ((pneg:(real)list->(real)list)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list))) [36]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PNEG_CONS]),30,29,28,27,26,25,35;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LAST_CONS]),30,29,28,27,26,25,36;
            (ODD:num->bool) ((degree:(real)list->num) (t:(real)list))
            ==> (LAST:(real)list->real)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list)) =
                (LAST:(real)list->real)
                ((pneg:(real)list->(real)list)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list))) [37]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun x -> then_ (RULE_ASSUM_TAC (REWRITE_RULE [x])) (ASSUME_TAC x))),19,18,17,16,21,24;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CLAIM (parse_term "ODD (degree t)")),19,18,17,16,21,23,37;
          (ODD:num->bool)
          ((degree:(real)list->num)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)))
          ==> (LAST:(real)list->real)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list)) =
              (real_neg:real->real)
              ((LAST:(real)list->real)
              ((pneg:(real)list->(real)list)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list)))) [38]
          proof
            assume (ODD:num->bool)
                   ((degree:(real)list->num)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list))) [39];
            (ODD:num->bool)
            ((SUC:num->num) ((degree:(real)list->num) (t:(real)list))) [40]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [DEGREE_CONS; ADD1; ADD_SYM]),19,18,17,16,39;
            (EVEN:num->bool) ((degree:(real)list->num) (t:(real)list)) [41]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_EQ_MP_TAC ODD_EVEN),19,18,17,16,39,40;
            (EVEN:num->bool) ((degree:(real)list->num) (t:(real)list))
            ==> (ODD:num->bool)
                ((degree:(real)list->num)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list)))
            ==> (normal:(real)list->bool) (t:(real)list)
            ==> ~((t:(real)list) = [])
            ==> (normal:(real)list->bool)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list))
            ==> (LAST:(real)list->real) (t:(real)list) =
                (LAST:(real)list->real)
                ((pneg:(real)list->(real)list) (t:(real)list)) /\
                ((ODD:num->bool)
                 ((degree:(real)list->num) (t:(real)list))
                 ==> (LAST:(real)list->real) (t:(real)list) =
                     (real_neg:real->real)
                     ((LAST:(real)list->real)
                     ((pneg:(real)list->(real)list) (t:(real)list))))
            ==> (LAST:(real)list->real)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list)) =
                (real_neg:real->real)
                ((LAST:(real)list->real)
                ((pneg:(real)list->(real)list)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list)))) [42]
            proof
              assume (EVEN:num->bool)
                     ((degree:(real)list->num) (t:(real)list)) [43];
              assume (ODD:num->bool)
                     ((degree:(real)list->num)
                     ((CONS:real->(real)list->(real)list) (h:real)
                     (t:(real)list))) [44];
              assume (normal:(real)list->bool) (t:(real)list) [45];
              assume ~((t:(real)list) = []) [46];
              assume (normal:(real)list->bool)
                     ((CONS:real->(real)list->(real)list) (h:real)
                     (t:(real)list)) [47];
              assume (LAST:(real)list->real) (t:(real)list) =
                     (LAST:(real)list->real)
                     ((pneg:(real)list->(real)list) (t:(real)list)) /\
                     ((ODD:num->bool)
                      ((degree:(real)list->num) (t:(real)list))
                      ==> (LAST:(real)list->real) (t:(real)list) =
                          (real_neg:real->real)
                          ((LAST:(real)list->real)
                          ((pneg:(real)list->(real)list)
                          (t:(real)list)))) [48];
              ~((poly_neg:(real)list->(real)list)
                ((pneg:(real)list->(real)list) (t:(real)list)) =
                []) [49]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [POLY_NEG_NIL; PNEG_NIL]),48,47,46,45,44,43;
              ~((poly_neg:(real)list->(real)list)
                ((pneg:(real)list->(real)list) (t:(real)list)) =
                [])
              ==> (LAST:(real)list->real)
                  ((pneg:(real)list->(real)list) (t:(real)list)) =
                  (real_neg:real->real)
                  ((LAST:(real)list->real)
                  ((CONS:real->(real)list->(real)list) (h:real)
                  ((poly_neg:(real)list->(real)list)
                  ((pneg:(real)list->(real)list) (t:(real)list))))) [50]
              proof
                assume ~((poly_neg:(real)list->(real)list)
                         ((pneg:(real)list->(real)list) (t:(real)list)) =
                         []) [51];
                (LAST:(real)list->real)
                ((pneg:(real)list->(real)list) (t:(real)list)) =
                (real_neg:real->real)
                ((real_neg:real->real)
                ((LAST:(real)list->real)
                ((pneg:(real)list->(real)list) (t:(real)list)))) [52]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (REAL_SIMP_TAC),48,47,46,45,44,43,51;
                (LAST:(real)list->real)
                ((pneg:(real)list->(real)list) (t:(real)list)) =
                (real_neg:real->real)
                ((LAST:(real)list->real)
                ((poly_neg:(real)list->(real)list)
                ((pneg:(real)list->(real)list) (t:(real)list)))) [53]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [NEG_LAST; PNEG_NIL]),48,47,46,45,44,43,51,52;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LAST_CONS]),48,47,46,45,44,43,51,53;
              (LAST:(real)list->real)
              ((pneg:(real)list->(real)list) (t:(real)list)) =
              (real_neg:real->real)
              ((LAST:(real)list->real)
              ((CONS:real->(real)list->(real)list) (h:real)
              ((poly_neg:(real)list->(real)list)
              ((pneg:(real)list->(real)list) (t:(real)list))))) [54]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "~(neg (pneg t) = [])")),48,47,46,45,44,43,49,50;
              (LAST:(real)list->real)
              ((pneg:(real)list->(real)list) (t:(real)list)) =
              (real_neg:real->real)
              ((LAST:(real)list->real)
              ((pneg:(real)list->(real)list)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list)))) [55]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PNEG_CONS]),48,47,46,45,44,43,54;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LAST_CONS]),48,47,46,45,44,43,55;
            (EVEN:num->bool) ((degree:(real)list->num) (t:(real)list))
            ==> (LAST:(real)list->real)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list)) =
                (real_neg:real->real)
                ((LAST:(real)list->real)
                ((pneg:(real)list->(real)list)
                ((CONS:real->(real)list->(real)list) (h:real)
                (t:(real)list)))) [56]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun x -> then_ (RULE_ASSUM_TAC (REWRITE_RULE [x])) (ASSUME_TAC x))),19,18,17,16,39,42;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CLAIM (parse_term "EVEN (degree t)")),19,18,17,16,39,41,56;
          (normal:(real)list->bool) (t:(real)list)
          ==> (ODD:num->bool)
              ((degree:(real)list->num)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list)))
          ==> (LAST:(real)list->real)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list)) =
              (real_neg:real->real)
              ((LAST:(real)list->real)
              ((pneg:(real)list->(real)list)
              ((CONS:real->(real)list->(real)list) (h:real)
              (t:(real)list)))) [57]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT STRIP_TAC),19,18,17,16,38;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (STRIP_TAC),19,18,17,16,20,38;
        (normal:(real)list->bool) (t:(real)list)
        ==> ((EVEN:num->bool)
             ((degree:(real)list->num)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)))
             ==> (LAST:(real)list->real)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list)) =
                 (LAST:(real)list->real)
                 ((pneg:(real)list->(real)list)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list)))) /\
            ((ODD:num->bool)
             ((degree:(real)list->num)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)))
             ==> (LAST:(real)list->real)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list)) =
                 (real_neg:real->real)
                 ((LAST:(real)list->real)
                 ((pneg:(real)list->(real)list)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list))))) [58]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (fun x -> then_ (RULE_ASSUM_TAC (REWRITE_RULE [x])) (ASSUME_TAC x))),4,6,12,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CLAIM (parse_term "normal t")),4,6,12,14,58;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CASES_ON (parse_term "t = []")),4,6,7,11;
  qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}))]);;
(* }}} *)

let PNEG_AUX_LENGTH = prove_by_refinement(
 `!p n. LENGTH (pneg_aux n p) = LENGTH p`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:2069:4:PNEG_AUX_LENGTH:0", {miz|forall p n. LENGTH (pneg_aux n p) = LENGTH p
proof
  set P = (\p:(real)list. forall n. LENGTH (pneg_aux n p) = LENGTH p);
  (P []) [empty] by SIMP_TAC, pneg_aux;
  now [step]
    let h be real;
    let t be (real)list;
    assume P t [ih];
    thus P (CONS h t) by SIMP_TAC, LENGTH, pneg_aux, ih;
  end;
qed by MATCH_MP_TAC list_INDUCT THEN BETA_TAC THEN CONJ_TAC, empty, step;
|miz}))]);;
(* }}} *)

let PNEG_LENGTH = prove_by_refinement(
 `!p. LENGTH (pneg p) = LENGTH p`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:2080:4:PNEG_LENGTH:0", {miz|forall p. LENGTH (pneg p) = LENGTH p
proof
  LENGTH (pneg ([] :(real)list)) = LENGTH ([] :(real)list) [base] by REWRITE_TAC [LENGTH; pneg; pneg_aux];
  now [step]
    let h be real;
    let t be (real)list;
    assume LENGTH (pneg t) = LENGTH t [hyp];
    thus LENGTH (pneg (CONS h t)) = LENGTH (CONS h t)
    proof
      SUC (LENGTH (pneg_aux (SUC 0) t)) = SUC (LENGTH t) [sufficient] by ASM_MESON_TAC [PNEG_AUX_LENGTH], hyp;
    qed by REWRITE_TAC [LENGTH; pneg; pneg_aux], sufficient;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))]);;
(* }}} *)

let LAST_PNEG_AUX_0 = prove_by_refinement(
 `!p n. ~(p = []) ==> ((LAST p = &0) <=> (LAST (pneg_aux n p) = &0))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:2091:4:LAST_PNEG_AUX_0:0", {miz|!(p:(real)list) (n:num).
    ~((p:(real)list) = [])
    ==> ((LAST:(real)list->real) (p:(real)list) =
         (real_of_num:num->real)0) =
        (LAST:(real)list->real)
        ((pneg_aux:num->(real)list->(real)list) (n:num) (p:(real)list)) =
        (real_of_num:num->real)0 [1]
proof
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
        (NIL :(real)list))))
     ((((=) :bool->bool->bool)
       ((((=) :real->real->bool)
         ((LAST :(real)list->real) (NIL :(real)list)))
        ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
      ((((=) :real->real->bool)
        ((LAST :(real)list->real)
         (((pneg_aux :num->(real)list->(real)list) (n :num))
          (NIL :(real)list))))
       ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))) [2]
    by REWRITE_TAC [];
  !(h:real) (t:(real)list).
      (!(n:num).
           ~((t:(real)list) = [])
           ==> ((LAST:(real)list->real) (t:(real)list) =
                (real_of_num:num->real)0) =
               (LAST:(real)list->real)
               ((pneg_aux:num->(real)list->(real)list) (n:num)
               (t:(real)list)) =
               (real_of_num:num->real)0)
      ==> (!(n:num).
               ~((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list) =
                 [])
               ==> ((LAST:(real)list->real)
                    ((CONS:real->(real)list->(real)list) (h:real)
                    (t:(real)list)) =
                    (real_of_num:num->real)0) =
                   (LAST:(real)list->real)
                   ((pneg_aux:num->(real)list->(real)list) (n:num)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list))) =
                   (real_of_num:num->real)0) [3]
  proof
    let h be real;
    let t be (real)list;
    assume !(n:num).
               ~((t:(real)list) = [])
               ==> ((LAST:(real)list->real) (t:(real)list) =
                    (real_of_num:num->real)0) =
                   (LAST:(real)list->real)
                   ((pneg_aux:num->(real)list->(real)list) (n:num)
                   (t:(real)list)) =
                   (real_of_num:num->real)0 [4];
    !(n:num).
        ~((CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
          [])
        ==> ((LAST:(real)list->real)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)) =
             (real_of_num:num->real)0) =
            (LAST:(real)list->real)
            ((pneg_aux:num->(real)list->(real)list) (n:num)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list))) =
            (real_of_num:num->real)0 [5]
    proof
      let n be num;
      (t:(real)list) = []
      ==> ((LAST:(real)list->real)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list)) =
           (real_of_num:num->real)0) =
          (LAST:(real)list->real)
          ((pneg_aux:num->(real)list->(real)list) (n:num)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
          (real_of_num:num->real)0 [6]
      proof
        assume (t:(real)list) = [] [7];
        (real_mul:real->real->real)
        ((real_pow:real->num->real)
         ((real_neg:real->real) ((real_of_num:num->real)1))
        (n:num))
        ((real_of_num:num->real)0) =
        (real_of_num:num->real)0 [8]
          by MIZ3_HOL_CONTEXT [""; ""] (REAL_SIMP_TAC),4,7;
        (h:real) = (real_of_num:num->real)0
        ==> (real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_neg:real->real) ((real_of_num:num->real)1))
            (n:num))
            (h:real) =
            (real_of_num:num->real)0 [9]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN SUBST1_TAC),4,7,8;
        (real_mul:real->real->real)
        ((real_pow:real->num->real)
         ((real_neg:real->real) ((real_of_num:num->real)1))
        (n:num))
        (h:real) =
        (real_of_num:num->real)0
        ==> (h:real) = (real_of_num:num->real)0 [10]
        proof
          assume (real_mul:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 (n:num))
                 (h:real) =
                 (real_of_num:num->real)0 [11];
          ~((real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
            (n:num) =
            (real_of_num:num->real)0)
          ==> (h:real) = (real_of_num:num->real)0 [12]
          proof
            assume ~((real_pow:real->num->real)
                     ((real_neg:real->real) ((real_of_num:num->real)1))
                     (n:num) =
                     (real_of_num:num->real)0) [13];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [REAL_ENTIRE]),4,7,11,13;
          (~((real_neg:real->real) ((real_of_num:num->real)1) =
             (real_of_num:num->real)0)
           ==> ~((real_pow:real->num->real)
                 ((real_neg:real->real) ((real_of_num:num->real)1))
                 (n:num) =
                 (real_of_num:num->real)0))
          ==> (h:real) = (real_of_num:num->real)0 [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "~(-- &1 = &0)")]),4,7,11,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (ISPECL [parse_term "-- &1"; parse_term "n:num"] POW_NZ)),4,7,11,14;
        ((h:real) = (real_of_num:num->real)0) =
        (real_mul:real->real->real)
        ((real_pow:real->num->real)
         ((real_neg:real->real) ((real_of_num:num->real)1))
        (n:num))
        (h:real) =
        (real_of_num:num->real)0 [15]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (EQ_TAC),4,7,9,10;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LAST; pneg; pneg_aux]),4,7,15;
      ~((t:(real)list) = [])
      ==> ((LAST:(real)list->real)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list)) =
           (real_of_num:num->real)0) =
          (LAST:(real)list->real)
          ((pneg_aux:num->(real)list->(real)list) (n:num)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
          (real_of_num:num->real)0 [16]
      proof
        assume ~((t:(real)list) = []) [17];
        ~((pneg_aux:num->(real)list->(real)list)
          ((SUC:num->num) (n:num))
          (t:(real)list) =
          []) [18]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [PNEG_AUX_NIL]),4,17;
        ~((pneg_aux:num->(real)list->(real)list)
          ((SUC:num->num) (n:num))
          (t:(real)list) =
          [])
        ==> ((LAST:(real)list->real)
             ((pneg_aux:num->(real)list->(real)list) (n:num)
             (t:(real)list)) =
             (real_of_num:num->real)0) =
            (LAST:(real)list->real)
            ((CONS:real->(real)list->(real)list)
             ((real_mul:real->real->real)
              ((real_pow:real->num->real)
               ((real_neg:real->real) ((real_of_num:num->real)1))
              (n:num))
             (h:real))
            ((pneg_aux:num->(real)list->(real)list)
             ((SUC:num->num) (n:num))
            (t:(real)list))) =
            (real_of_num:num->real)0 [19]
        proof
          assume ~((pneg_aux:num->(real)list->(real)list)
                   ((SUC:num->num) (n:num))
                   (t:(real)list) =
                   []) [20];
          ((LAST:(real)list->real)
           ((pneg_aux:num->(real)list->(real)list) (n:num)
           (t:(real)list)) =
           (real_of_num:num->real)0) =
          (LAST:(real)list->real)
          ((pneg_aux:num->(real)list->(real)list)
           ((SUC:num->num) (n:num))
          (t:(real)list)) =
          (real_of_num:num->real)0 [21]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),4,17,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [LAST_CONS]),4,17,20,21;
        ((LAST:(real)list->real)
         ((pneg_aux:num->(real)list->(real)list) (n:num)
         (t:(real)list)) =
         (real_of_num:num->real)0) =
        (LAST:(real)list->real)
        ((CONS:real->(real)list->(real)list)
         ((real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_neg:real->real) ((real_of_num:num->real)1))
          (n:num))
         (h:real))
        ((pneg_aux:num->(real)list->(real)list)
         ((SUC:num->num) (n:num))
        (t:(real)list))) =
        (real_of_num:num->real)0 [22]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (CLAIM (parse_term "~(pneg_aux (SUC n) t = [])")),4,17,18,19;
        ((LAST:(real)list->real)
         ((pneg_aux:num->(real)list->(real)list) (n:num)
         (t:(real)list)) =
         (real_of_num:num->real)0) =
        (LAST:(real)list->real)
        ((pneg_aux:num->(real)list->(real)list) (n:num)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
        (real_of_num:num->real)0 [23]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [pneg_aux]),4,17,22;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [LAST_CONS]),4,17,23;
      ((LAST:(real)list->real)
       ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
       (real_of_num:num->real)0) =
      (LAST:(real)list->real)
      ((pneg_aux:num->(real)list->(real)list) (n:num)
      ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))) =
      (real_of_num:num->real)0 [24]
        by MIZ3_HOL_BRANCHES [""] 2 (CASES_ON (parse_term "t = []")),4,6,16;
    qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN IGNORE),4,24;
  qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}))]);;
(* }}} *)

let LAST_PNEG_0 = prove_by_refinement(
 `!p n. ~(p = []) ==> ((LAST p = &0) = (LAST (pneg p) = &0))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:2123:4:LAST_PNEG_0:0", {miz|forall p (n:?182814).
    ~(p = []) ==> (LAST p = &0 <=> LAST (pneg p) = &0)
proof
  (((!) :(?182814->bool)->bool)
   (\(n :?182814).
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       ((((=) :(real)list->(real)list->bool) (NIL :(real)list))
        (NIL :(real)list))))
     ((((=) :bool->bool->bool)
       ((((=) :real->real->bool)
         ((LAST :(real)list->real) (NIL :(real)list)))
        ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))
      ((((=) :real->real->bool)
        ((LAST :(real)list->real)
         ((pneg :(real)list->(real)list) (NIL :(real)list))))
       ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))) [base] by MESON_TAC [LAST_PNEG_AUX_0; pneg];
  now [step]
    let h be real;
    let t be (real)list;
    assume forall (n:?182814). ~(t = []) ==> (LAST t = &0 <=> LAST (pneg t) = &0) [hyp];
    thus forall (n:?182814).
        ~(CONS h t = [])
        ==> (LAST (CONS h t) = &0 <=> LAST (pneg (CONS h t)) = &0) by MESON_TAC [LAST_PNEG_AUX_0; pneg], hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))]);;
(* }}} *)

let PNEG_LAST = prove_by_refinement(
  `!p. ~(p = []) ==> (LAST (pneg p) = LAST p) \/ (LAST (pneg p) = -- LAST p)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:2131:4:PNEG_LAST:0", {miz|!(p:(real)list).
    ~((p:(real)list) = [])
    ==> (LAST:(real)list->real)
        ((pneg:(real)list->(real)list) (p:(real)list)) =
        (LAST:(real)list->real) (p:(real)list) \/
        (LAST:(real)list->real)
        ((pneg:(real)list->(real)list) (p:(real)list)) =
        (real_neg:real->real) ((LAST:(real)list->real) (p:(real)list)) [1]
proof
  let p be (real)list;
  assume ~((p:(real)list) = []) [2];
  (normal:(real)list->bool) (p:(real)list)
  ==> (LAST:(real)list->real)
      ((pneg:(real)list->(real)list) (p:(real)list)) =
      (LAST:(real)list->real) (p:(real)list) \/
      (LAST:(real)list->real)
      ((pneg:(real)list->(real)list) (p:(real)list)) =
      (real_neg:real->real) ((LAST:(real)list->real) (p:(real)list)) [3]
  proof
    assume (normal:(real)list->bool) (p:(real)list) [4];
    ((ODD:num->bool) ((degree:(real)list->num) (p:(real)list))
     ==> (LAST:(real)list->real) (p:(real)list) =
         (real_neg:real->real)
         ((LAST:(real)list->real)
         ((pneg:(real)list->(real)list) (p:(real)list))))
    ==> ((EVEN:num->bool) ((degree:(real)list->num) (p:(real)list))
         ==> (LAST:(real)list->real) (p:(real)list) =
             (LAST:(real)list->real)
             ((pneg:(real)list->(real)list) (p:(real)list)))
    ==> (LAST:(real)list->real)
        ((pneg:(real)list->(real)list) (p:(real)list)) =
        (LAST:(real)list->real) (p:(real)list) \/
        (LAST:(real)list->real)
        ((pneg:(real)list->(real)list) (p:(real)list)) =
        (real_neg:real->real) ((LAST:(real)list->real) (p:(real)list)) [5]
    proof
      assume (ODD:num->bool) ((degree:(real)list->num) (p:(real)list))
             ==> (LAST:(real)list->real) (p:(real)list) =
                 (real_neg:real->real)
                 ((LAST:(real)list->real)
                 ((pneg:(real)list->(real)list) (p:(real)list))) [6];
      assume (EVEN:num->bool) ((degree:(real)list->num) (p:(real)list))
             ==> (LAST:(real)list->real) (p:(real)list) =
               (LAST:(real)list->real)
               ((pneg:(real)list->(real)list) (p:(real)list)) [7];
      (EVEN:num->bool) ((degree:(real)list->num) (p:(real)list))
      ==> (LAST:(real)list->real)
          ((pneg:(real)list->(real)list) (p:(real)list)) =
          (LAST:(real)list->real) (p:(real)list) \/
          (LAST:(real)list->real)
          ((pneg:(real)list->(real)list) (p:(real)list)) =
          (real_neg:real->real)
          ((LAST:(real)list->real) (p:(real)list)) [8]
      proof
        assume (EVEN:num->bool)
               ((degree:(real)list->num) (p:(real)list)) [9];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),2,4,7,6,9;
      (ODD:num->bool) ((degree:(real)list->num) (p:(real)list))
      ==> (LAST:(real)list->real)
          ((pneg:(real)list->(real)list) (p:(real)list)) =
          (LAST:(real)list->real) (p:(real)list) \/
          (LAST:(real)list->real)
          ((pneg:(real)list->(real)list) (p:(real)list)) =
          (real_neg:real->real)
          ((LAST:(real)list->real) (p:(real)list)) [10]
      proof
        assume (ODD:num->bool)
               ((degree:(real)list->num) (p:(real)list)) [11];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC (!REAL_REWRITES)),2,4,7,6,11;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (DISJ_CASES_TAC (ISPEC (parse_term "degree p") EVEN_OR_ODD)),2,4,7,6,8,10;
    ((EVEN:num->bool) ((degree:(real)list->num) (p:(real)list))
     ==> (LAST:(real)list->real) (p:(real)list) =
         (LAST:(real)list->real)
         ((pneg:(real)list->(real)list) (p:(real)list))) /\
    ((ODD:num->bool) ((degree:(real)list->num) (p:(real)list))
     ==> (LAST:(real)list->real) (p:(real)list) =
         (real_neg:real->real)
         ((LAST:(real)list->real)
         ((pneg:(real)list->(real)list) (p:(real)list))))
    ==> (LAST:(real)list->real)
        ((pneg:(real)list->(real)list) (p:(real)list)) =
        (LAST:(real)list->real) (p:(real)list) \/
        (LAST:(real)list->real)
        ((pneg:(real)list->(real)list) (p:(real)list)) =
        (real_neg:real->real) ((LAST:(real)list->real) (p:(real)list)) [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),2,4,5;
    ((normal:(real)list->bool) (p:(real)list)
     ==> ((EVEN:num->bool) ((degree:(real)list->num) (p:(real)list))
          ==> (LAST:(real)list->real) (p:(real)list) =
              (LAST:(real)list->real)
              ((pneg:(real)list->(real)list) (p:(real)list))) /\
         ((ODD:num->bool) ((degree:(real)list->num) (p:(real)list))
          ==> (LAST:(real)list->real) (p:(real)list) =
              (real_neg:real->real)
              ((LAST:(real)list->real)
              ((pneg:(real)list->(real)list) (p:(real)list)))))
    ==> (LAST:(real)list->real)
        ((pneg:(real)list->(real)list) (p:(real)list)) =
        (LAST:(real)list->real) (p:(real)list) \/
        (LAST:(real)list->real)
        ((pneg:(real)list->(real)list) (p:(real)list)) =
        (real_neg:real->real) ((LAST:(real)list->real) (p:(real)list)) [13]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),2,4,12;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (ISPEC (parse_term "p:real list") POLY_PNEG_LAST)),2,4,13;
  ~(normal:(real)list->bool) (p:(real)list)
  ==> (LAST:(real)list->real)
      ((pneg:(real)list->(real)list) (p:(real)list)) =
      (LAST:(real)list->real) (p:(real)list) \/
      (LAST:(real)list->real)
      ((pneg:(real)list->(real)list) (p:(real)list)) =
      (real_neg:real->real) ((LAST:(real)list->real) (p:(real)list)) [14]
  proof
    assume ~(normal:(real)list->bool) (p:(real)list) [15];
    ~(0 < (LENGTH:(real)list->num) (p:(real)list)) \/
    (LAST:(real)list->real) (p:(real)list) = (real_of_num:num->real)0
    ==> (LAST:(real)list->real)
        ((pneg:(real)list->(real)list) (p:(real)list)) =
        (LAST:(real)list->real) (p:(real)list) \/
        (LAST:(real)list->real)
        ((pneg:(real)list->(real)list) (p:(real)list)) =
        (real_neg:real->real) ((LAST:(real)list->real) (p:(real)list)) [16]
    proof
      assume ~(0 < (LENGTH:(real)list->num) (p:(real)list)) \/
             (LAST:(real)list->real) (p:(real)list) =
             (real_of_num:num->real)0 [17];
      ~(0 < (LENGTH:(real)list->num) (p:(real)list))
      ==> (LAST:(real)list->real)
          ((pneg:(real)list->(real)list) (p:(real)list)) =
          (LAST:(real)list->real) (p:(real)list) \/
          (LAST:(real)list->real)
          ((pneg:(real)list->(real)list) (p:(real)list)) =
          (real_neg:real->real)
          ((LAST:(real)list->real) (p:(real)list)) [18]
      proof
        assume ~(0 < (LENGTH:(real)list->num) (p:(real)list)) [19];
        ~(0 < (LENGTH:(real)list->num) (p:(real)list))
        ==> (LENGTH:(real)list->num) (p:(real)list) = 0 [20]
          by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),2;
        (LENGTH:(real)list->num) (p:(real)list) = 0 [21]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),2,19,20;
        (LENGTH:(real)list->num) (p:(real)list) = 0
        ==> (LAST:(real)list->real)
            ((pneg:(real)list->(real)list) (p:(real)list)) =
            (LAST:(real)list->real) (p:(real)list) \/
            (LAST:(real)list->real)
            ((pneg:(real)list->(real)list) (p:(real)list)) =
            (real_neg:real->real)
            ((LAST:(real)list->real) (p:(real)list)) [22]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LENGTH_0]),2,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CLAIM (parse_term "LENGTH p = 0")),2,19,21,22;
      (LAST:(real)list->real) (p:(real)list) = (real_of_num:num->real)0
      ==> (LAST:(real)list->real)
          ((pneg:(real)list->(real)list) (p:(real)list)) =
          (LAST:(real)list->real) (p:(real)list) \/
          (LAST:(real)list->real)
          ((pneg:(real)list->(real)list) (p:(real)list)) =
          (real_neg:real->real)
          ((LAST:(real)list->real) (p:(real)list)) [23]
      proof
        assume (LAST:(real)list->real) (p:(real)list) =
               (real_of_num:num->real)0 [24];
        (LAST:(real)list->real)
        ((pneg:(real)list->(real)list) (p:(real)list)) =
        (real_of_num:num->real)0 [25]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LAST_PNEG_0]),2,24;
        (LAST:(real)list->real)
        ((pneg:(real)list->(real)list) (p:(real)list)) =
        (real_of_num:num->real)0 \/
        (LAST:(real)list->real)
        ((pneg:(real)list->(real)list) (p:(real)list)) =
        (real_neg:real->real) ((real_of_num:num->real)0) [26]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISJ1_TAC),2,24,25;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),2,24,26;
      ~(0 < (LENGTH:(real)list->num) (p:(real)list)) \/
      (LAST:(real)list->real) (p:(real)list) = (real_of_num:num->real)0
      ==> (LAST:(real)list->real)
          ((pneg:(real)list->(real)list) (p:(real)list)) =
          (LAST:(real)list->real) (p:(real)list) \/
          (LAST:(real)list->real)
          ((pneg:(real)list->(real)list) (p:(real)list)) =
          (real_neg:real->real)
          ((LAST:(real)list->real) (p:(real)list)) [27]
        by MIZ3_HOL_BRANCHES [""] 2 (STRIP_TAC),2,18,23;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),2,17,27;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_ASSUMS [NORMAL_ID; DE_MORGAN_THM]),2,15,16;
qed
  by MIZ3_HOL_BRANCHES [""] 2 (CASES_ON (parse_term "normal p")),2,3,14;
|miz}))]);;
(* }}} *)

let NORMAL_PNEG = prove_by_refinement(
 `!p. normal p = normal (pneg p)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:2154:4:NORMAL_PNEG:0", {miz|forall p. normal p <=> normal (pneg p)
proof
  forall p.
      0 < LENGTH p /\ ~(LAST p = &0) <=>
      0 < LENGTH (pneg p) /\ ~(LAST (pneg p) = &0) [sufficient]
  proof
    let p be (real)list;
    0 < LENGTH p /\ ~(LAST p = &0)
    ==> 0 < LENGTH (pneg p) /\ ~(LAST (pneg p) = &0) [forward]
    proof
      now [first]
        assume 0 < LENGTH p [hyp];
        assume ~(LAST p = &0) [hyp2];
        thus 0 < LENGTH (pneg p) by ASM_MESON_TAC [PNEG_LENGTH], hyp, hyp2;
      end;
      now [second]
        assume 0 < LENGTH p [hyp3];
        assume ~(LAST p = &0) [hyp4];
        assume LAST (pneg p) = &0 [hyp5];
        thus false
        proof
          (~(p = []) ==> LAST (pneg p) = LAST p \/ LAST (pneg p) = --LAST p)
          ==> false [sufficient2]
          proof
            ~(p = []) [first2] by ASM_MESON_TAC [LENGTH_NZ], hyp3, hyp4, hyp5;
            ~(p = [])
            ==> (~(p = []) ==> LAST (pneg p) = LAST p \/ LAST (pneg p) = --LAST p)
            ==> false [second2]
            proof
              assume ~(p = []) [hyp6];
              ~(&0 = --LAST p) [sufficient3] by (EVERY_ASSUM MP_TAC THEN REAL_ARITH_TAC), hyp3, hyp4, hyp5, hyp6;
            qed by ASM_REWRITE_TAC [], hyp3, hyp4, hyp5, hyp6, sufficient3;
          qed by CLAIM (parse_term "~(p = [])"), hyp3, hyp4, hyp5, first2, second2;
        qed by MP_TAC (ISPEC (parse_term "p:real list") PNEG_LAST), hyp3, hyp4, hyp5, sufficient2;
      end;
    qed by REPEAT STRIP_TAC, first, second;
    0 < LENGTH (pneg p) /\ ~(LAST (pneg p) = &0)
    ==> 0 < LENGTH p /\ ~(LAST p = &0) [backward]
    proof
      now [first3]
        assume 0 < LENGTH (pneg p) [hyp7];
        assume ~(LAST (pneg p) = &0) [hyp8];
        thus 0 < LENGTH p by (ONCE_REWRITE_TAC [GSYM PNEG_LENGTH] THEN ASM_REWRITE_TAC []), hyp7, hyp8;
      end;
      now [second3]
        assume 0 < LENGTH (pneg p) [hyp9];
        assume ~(LAST (pneg p) = &0) [hyp10];
        assume LAST p = &0 [hyp11];
        thus false
        proof
          (~(p = []) ==> LAST (pneg p) = LAST p \/ LAST (pneg p) = --LAST p)
          ==> false [sufficient4]
          proof
            ~(p = []) [first4] by ASM_MESON_TAC [LENGTH_NZ; PNEG_LENGTH], hyp9, hyp10, hyp11;
            ~(p = [])
            ==> (~(p = []) ==> LAST (pneg p) = LAST p \/ LAST (pneg p) = --LAST p)
            ==> false [second4]
            proof
              assume ~(p = []) [hyp12];
              ~(LAST (pneg p) = -- &0) [sufficient5] by (EVERY_ASSUM MP_TAC THEN REAL_ARITH_TAC), hyp9, hyp10, hyp11, hyp12;
            qed by ASM_REWRITE_TAC [], hyp9, hyp10, hyp11, hyp12, sufficient5;
          qed by CLAIM (parse_term "~(p = [])"), hyp9, hyp10, hyp11, first4, second4;
        qed by MP_TAC (ISPEC (parse_term "p:real list") PNEG_LAST), hyp9, hyp10, hyp11, sufficient4;
      end;
    qed by REPEAT STRIP_TAC, first3, second3;
  qed by EQ_TAC, forward, backward;
qed by REWRITE_TAC [NORMAL_ID], sufficient;
|miz}))]);;
(* }}} *)

let PNEG_AUX_NORMALIZE_LENGTH = prove_by_refinement(
 `!p n. LENGTH (normalize (pneg_aux n p)) = LENGTH (normalize p)`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:2182:4:PNEG_AUX_NORMALIZE_LENGTH:0", {miz|!(p:(real)list) (n:num).
    (LENGTH:(real)list->num)
    ((normalize:(real)list->(real)list)
    ((pneg_aux:num->(real)list->(real)list) (n:num) (p:(real)list))) =
    (LENGTH:(real)list->num)
    ((normalize:(real)list->(real)list) (p:(real)list)) [1]
proof
  !(n:num).
      (LENGTH:(real)list->num)
      ((normalize:(real)list->(real)list)
      ((pneg_aux:num->(real)list->(real)list) (n:num) [])) =
      (LENGTH:(real)list->num) ((normalize:(real)list->(real)list) []) [2]
    by REWRITE_TAC [normalize; LENGTH; pneg_aux];
  !(h:real) (t:(real)list).
      (!(n:num).
           (LENGTH:(real)list->num)
           ((normalize:(real)list->(real)list)
           ((pneg_aux:num->(real)list->(real)list) (n:num)
           (t:(real)list))) =
           (LENGTH:(real)list->num)
           ((normalize:(real)list->(real)list) (t:(real)list)))
      ==> (!(n:num).
               (LENGTH:(real)list->num)
               ((normalize:(real)list->(real)list)
               ((pneg_aux:num->(real)list->(real)list) (n:num)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)))) =
               (LENGTH:(real)list->num)
               ((normalize:(real)list->(real)list)
               ((CONS:real->(real)list->(real)list) (h:real)
               (t:(real)list)))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume !(n:num).
               (LENGTH:(real)list->num)
               ((normalize:(real)list->(real)list)
               ((pneg_aux:num->(real)list->(real)list) (n:num)
               (t:(real)list))) =
               (LENGTH:(real)list->num)
               ((normalize:(real)list->(real)list) (t:(real)list)) [4];
    !(n:num).
        (LENGTH:(real)list->num)
        (if (normalize:(real)list->(real)list)
            ((pneg_aux:num->(real)list->(real)list)
             ((SUC:num->num) (n:num))
            (t:(real)list)) =
            []
         then if (real_mul:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 (n:num))
                 (h:real) =
                 (real_of_num:num->real)0
              then []
              else [(real_mul:real->real->real)
                    ((real_pow:real->num->real)
                     ((real_neg:real->real) ((real_of_num:num->real)1))
                    (n:num))
                    (h:real)]
         else (CONS:real->(real)list->(real)list)
              ((real_mul:real->real->real)
               ((real_pow:real->num->real)
                ((real_neg:real->real) ((real_of_num:num->real)1))
               (n:num))
              (h:real))
              ((normalize:(real)list->(real)list)
              ((pneg_aux:num->(real)list->(real)list)
               ((SUC:num->num) (n:num))
              (t:(real)list)))) =
        (LENGTH:(real)list->num)
        (if (normalize:(real)list->(real)list) (t:(real)list) = []
         then if (h:real) = (real_of_num:num->real)0
              then []
              else [(h:real)]
         else (CONS:real->(real)list->(real)list) (h:real)
              ((normalize:(real)list->(real)list) (t:(real)list))) [5]
    proof
      let n be num;
      (h:real) = (real_of_num:num->real)0
      ==> (normalize:(real)list->(real)list) (t:(real)list) = []
      ==> (real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_neg:real->real) ((real_of_num:num->real)1))
          (n:num))
          (h:real) =
          (real_of_num:num->real)0
      ==> (normalize:(real)list->(real)list)
          ((pneg_aux:num->(real)list->(real)list)
           ((SUC:num->num) (n:num))
          (t:(real)list)) =
          []
      ==> (LENGTH:(real)list->num) [] = (LENGTH:(real)list->num) [] [6]
      proof
        assume (h:real) = (real_of_num:num->real)0 [7];
        assume (normalize:(real)list->(real)list) (t:(real)list) = [] [8];
        assume (real_mul:real->real->real)
               ((real_pow:real->num->real)
                ((real_neg:real->real) ((real_of_num:num->real)1))
               (n:num))
               (h:real) =
               (real_of_num:num->real)0 [9];
        assume (normalize:(real)list->(real)list)
               ((pneg_aux:num->(real)list->(real)list)
                ((SUC:num->num) (n:num))
               (t:(real)list)) =
               [] [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (TRY (ASM_SIMP_TAC (!LIST_REWRITES))),4,10,9,8,7;
      ~((h:real) = (real_of_num:num->real)0)
      ==> (normalize:(real)list->(real)list) (t:(real)list) = []
      ==> (real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_neg:real->real) ((real_of_num:num->real)1))
          (n:num))
          (h:real) =
          (real_of_num:num->real)0
      ==> (normalize:(real)list->(real)list)
          ((pneg_aux:num->(real)list->(real)list)
           ((SUC:num->num) (n:num))
          (t:(real)list)) =
          []
      ==> (LENGTH:(real)list->num) [] =
          (LENGTH:(real)list->num) [(h:real)] [11]
      proof
        assume ~((h:real) = (real_of_num:num->real)0) [12];
        assume (normalize:(real)list->(real)list) (t:(real)list) = [] [13];
        assume (real_mul:real->real->real)
               ((real_pow:real->num->real)
                ((real_neg:real->real) ((real_of_num:num->real)1))
               (n:num))
               (h:real) =
               (real_of_num:num->real)0 [14];
        assume (normalize:(real)list->(real)list)
               ((pneg_aux:num->(real)list->(real)list)
                ((SUC:num->num) (n:num))
               (t:(real)list)) =
               [] [15];
        ~((real_neg:real->real) ((real_of_num:num->real)1) =
          (real_of_num:num->real)0) [16]
          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-0"] (REAL_ARITH_TAC),14,12;
        ~((real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
          (n:num) =
          (real_of_num:num->real)0) [17]
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-0"] 1 (MATCH_MP_TAC REAL_POW_NZ),14,12,16;
        ~((real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
          (n:num) =
          (real_of_num:num->real)0)
        ==> 0 = (SUC:num->num) 0 [18]
        proof
          assume ~((real_pow:real->num->real)
                   ((real_neg:real->real) ((real_of_num:num->real)1))
                   (n:num) =
                   (real_of_num:num->real)0) [19];
        qed
          by MIZ3_HOL_CONTEXT ["Z-2"; "Z-0"; ""] (ASM_MESON_TAC [REAL_ENTIRE]),14,12,19;
        0 = (SUC:num->num) 0 [20]
          by MIZ3_HOL_BRANCHES ["Z-2"; "Z-0"] 2 (CLAIM (parse_term "~(-- &1 pow n = &0)")),14,12,17,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (TRY (ASM_SIMP_TAC (!LIST_REWRITES))),4,15,14,13,12,20;
      ~((normalize:(real)list->(real)list) (t:(real)list) = [])
      ==> (real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_neg:real->real) ((real_of_num:num->real)1))
          (n:num))
          (h:real) =
          (real_of_num:num->real)0
      ==> (normalize:(real)list->(real)list)
          ((pneg_aux:num->(real)list->(real)list)
           ((SUC:num->num) (n:num))
          (t:(real)list)) =
          []
      ==> (LENGTH:(real)list->num) [] =
          (LENGTH:(real)list->num)
          ((CONS:real->(real)list->(real)list) (h:real)
          ((normalize:(real)list->(real)list) (t:(real)list))) [21]
      proof
        assume ~((normalize:(real)list->(real)list) (t:(real)list) =
                 []) [22];
        assume (real_mul:real->real->real)
               ((real_pow:real->num->real)
                ((real_neg:real->real) ((real_of_num:num->real)1))
               (n:num))
               (h:real) =
               (real_of_num:num->real)0 [23];
        assume (normalize:(real)list->(real)list)
               ((pneg_aux:num->(real)list->(real)list)
                ((SUC:num->num) (n:num))
               (t:(real)list)) =
               [] [24];
        0 =
        (SUC:num->num)
        ((LENGTH:(real)list->num)
        ((normalize:(real)list->(real)list) (t:(real)list))) [25]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LENGTH_0]),4,24,23,22;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (TRY (ASM_SIMP_TAC (!LIST_REWRITES))),4,24,23,22,25;
      (h:real) = (real_of_num:num->real)0
      ==> (normalize:(real)list->(real)list) (t:(real)list) = []
      ==> ~((real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_neg:real->real) ((real_of_num:num->real)1))
            (n:num))
            (h:real) =
            (real_of_num:num->real)0)
      ==> (normalize:(real)list->(real)list)
          ((pneg_aux:num->(real)list->(real)list)
           ((SUC:num->num) (n:num))
          (t:(real)list)) =
          []
      ==> (LENGTH:(real)list->num)
          [(real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
           (n:num))
           (h:real)] =
          (LENGTH:(real)list->num) [] [26]
      proof
        assume (h:real) = (real_of_num:num->real)0 [27];
        assume (normalize:(real)list->(real)list) (t:(real)list) = [] [28];
        assume ~((real_mul:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 (n:num))
                 (h:real) =
                 (real_of_num:num->real)0) [29];
        assume (normalize:(real)list->(real)list)
               ((pneg_aux:num->(real)list->(real)list)
                ((SUC:num->num) (n:num))
               (t:(real)list)) =
               [] [30];
        ~((real_neg:real->real) ((real_of_num:num->real)1) =
          (real_of_num:num->real)0) [31]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,30,29,28,27;
        ~((real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
          (n:num) =
          (real_of_num:num->real)0) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_NZ),4,30,29,28,27,31;
        ~((real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
          (n:num) =
          (real_of_num:num->real)0)
        ==> (SUC:num->num) 0 = 0 [33]
        proof
          assume ~((real_pow:real->num->real)
                   ((real_neg:real->real) ((real_of_num:num->real)1))
                   (n:num) =
                   (real_of_num:num->real)0) [34];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_ENTIRE]),4,30,29,28,27,34;
        (SUC:num->num) 0 = 0 [35]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CLAIM (parse_term "~(-- &1 pow n = &0)")),4,30,29,28,27,32,33;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (TRY (ASM_SIMP_TAC (!LIST_REWRITES))),4,30,29,28,27,35;
      ~((h:real) = (real_of_num:num->real)0)
      ==> (normalize:(real)list->(real)list) (t:(real)list) = []
      ==> ~((real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_neg:real->real) ((real_of_num:num->real)1))
            (n:num))
            (h:real) =
            (real_of_num:num->real)0)
      ==> (normalize:(real)list->(real)list)
          ((pneg_aux:num->(real)list->(real)list)
           ((SUC:num->num) (n:num))
          (t:(real)list)) =
          []
      ==> (LENGTH:(real)list->num)
          [(real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
           (n:num))
           (h:real)] =
          (LENGTH:(real)list->num) [(h:real)] [36]
      proof
        assume ~((h:real) = (real_of_num:num->real)0) [37];
        assume (normalize:(real)list->(real)list) (t:(real)list) = [] [38];
        assume ~((real_mul:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 (n:num))
                 (h:real) =
                 (real_of_num:num->real)0) [39];
        assume (normalize:(real)list->(real)list)
               ((pneg_aux:num->(real)list->(real)list)
                ((SUC:num->num) (n:num))
               (t:(real)list)) =
               [] [40];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (TRY (ASM_SIMP_TAC (!LIST_REWRITES))),4,40,39,38,37;
      ~((normalize:(real)list->(real)list) (t:(real)list) = [])
      ==> ~((real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_neg:real->real) ((real_of_num:num->real)1))
            (n:num))
            (h:real) =
            (real_of_num:num->real)0)
      ==> (normalize:(real)list->(real)list)
          ((pneg_aux:num->(real)list->(real)list)
           ((SUC:num->num) (n:num))
          (t:(real)list)) =
          []
      ==> (LENGTH:(real)list->num)
          [(real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
           (n:num))
           (h:real)] =
          (LENGTH:(real)list->num)
          ((CONS:real->(real)list->(real)list) (h:real)
          ((normalize:(real)list->(real)list) (t:(real)list))) [41]
      proof
        assume ~((normalize:(real)list->(real)list) (t:(real)list) =
                 []) [42];
        assume ~((real_mul:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 (n:num))
                 (h:real) =
                 (real_of_num:num->real)0) [43];
        assume (normalize:(real)list->(real)list)
               ((pneg_aux:num->(real)list->(real)list)
                ((SUC:num->num) (n:num))
               (t:(real)list)) =
               [] [44];
        (SUC:num->num) 0 =
        (SUC:num->num)
        ((LENGTH:(real)list->num)
        ((normalize:(real)list->(real)list) (t:(real)list))) [45]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LENGTH_0]),4,44,43,42;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (TRY (ASM_SIMP_TAC (!LIST_REWRITES))),4,44,43,42,45;
      (h:real) = (real_of_num:num->real)0
      ==> (normalize:(real)list->(real)list) (t:(real)list) = []
      ==> ~((normalize:(real)list->(real)list)
            ((pneg_aux:num->(real)list->(real)list)
             ((SUC:num->num) (n:num))
            (t:(real)list)) =
            [])
      ==> (LENGTH:(real)list->num)
          ((CONS:real->(real)list->(real)list)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_neg:real->real) ((real_of_num:num->real)1))
            (n:num))
           (h:real))
          ((normalize:(real)list->(real)list)
          ((pneg_aux:num->(real)list->(real)list)
           ((SUC:num->num) (n:num))
          (t:(real)list)))) =
          (LENGTH:(real)list->num) [] [46]
      proof
        assume (h:real) = (real_of_num:num->real)0 [47];
        assume (normalize:(real)list->(real)list) (t:(real)list) = [] [48];
        assume ~((normalize:(real)list->(real)list)
                 ((pneg_aux:num->(real)list->(real)list)
                  ((SUC:num->num) (n:num))
                 (t:(real)list)) =
                 []) [49];
        (SUC:num->num) 0 = 0 [50]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LENGTH_0]),4,49,48,47;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (TRY (ASM_SIMP_TAC (!LIST_REWRITES))),4,49,48,47,50;
      ~((h:real) = (real_of_num:num->real)0)
      ==> (normalize:(real)list->(real)list) (t:(real)list) = []
      ==> ~((normalize:(real)list->(real)list)
            ((pneg_aux:num->(real)list->(real)list)
             ((SUC:num->num) (n:num))
            (t:(real)list)) =
            [])
      ==> (LENGTH:(real)list->num)
          ((CONS:real->(real)list->(real)list)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_neg:real->real) ((real_of_num:num->real)1))
            (n:num))
           (h:real))
          ((normalize:(real)list->(real)list)
          ((pneg_aux:num->(real)list->(real)list)
           ((SUC:num->num) (n:num))
          (t:(real)list)))) =
          (LENGTH:(real)list->num) [(h:real)] [51]
      proof
        assume ~((h:real) = (real_of_num:num->real)0) [52];
        assume (normalize:(real)list->(real)list) (t:(real)list) = [] [53];
        assume ~((normalize:(real)list->(real)list)
                 ((pneg_aux:num->(real)list->(real)list)
                  ((SUC:num->num) (n:num))
                 (t:(real)list)) =
                 []) [54];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (TRY (ASM_SIMP_TAC (!LIST_REWRITES))),4,54,53,52;
      ~((normalize:(real)list->(real)list) (t:(real)list) = [])
      ==> ~((normalize:(real)list->(real)list)
            ((pneg_aux:num->(real)list->(real)list)
             ((SUC:num->num) (n:num))
            (t:(real)list)) =
            [])
      ==> (LENGTH:(real)list->num)
          ((CONS:real->(real)list->(real)list)
           ((real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_neg:real->real) ((real_of_num:num->real)1))
            (n:num))
           (h:real))
          ((normalize:(real)list->(real)list)
          ((pneg_aux:num->(real)list->(real)list)
           ((SUC:num->num) (n:num))
          (t:(real)list)))) =
          (LENGTH:(real)list->num)
          ((CONS:real->(real)list->(real)list) (h:real)
          ((normalize:(real)list->(real)list) (t:(real)list))) [55]
      proof
        assume ~((normalize:(real)list->(real)list) (t:(real)list) =
                 []) [56];
        assume ~((normalize:(real)list->(real)list)
                 ((pneg_aux:num->(real)list->(real)list)
                  ((SUC:num->num) (n:num))
                 (t:(real)list)) =
                 []) [57];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (TRY (ASM_SIMP_TAC (!LIST_REWRITES))),4,57,56;
    qed
      by MIZ3_HOL_BRANCHES [""] 9 (REPEAT COND_CASES_TAC),4,6,11,21,26,36,41,46,51,55;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [normalize; LENGTH; pneg; pneg_aux]),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}))]);;

(* }}} *)

let PNEG_NORMALIZE_LENGTH = prove_by_refinement(
 `!p n. LENGTH (normalize (pneg p)) = LENGTH (normalize p)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:2211:4:PNEG_NORMALIZE_LENGTH:0", {miz|forall p (n:?182964).
    LENGTH (normalize (pneg p)) = LENGTH (normalize p)
proof
  forall (n:?182964).
      LENGTH (normalize (pneg [])) = LENGTH (normalize []) [base] by REWRITE_TAC [pneg];
  now [step]
    let h be real;
    let t be (real)list;
    assume forall (n:?182964). LENGTH (normalize (pneg t)) = LENGTH (normalize t) [hyp];
    thus forall (n:?182964).
        LENGTH (normalize (pneg (CONS h t))) =
        LENGTH (normalize (CONS h t)) by ASM_MESON_TAC [PNEG_AUX_NORMALIZE_LENGTH; pneg; pneg_aux], hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))]);;
(* }}} *)

let DEGREE_PNEG = prove_by_refinement(
 `!p. degree (pneg p) = degree p`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:2221:4:DEGREE_PNEG:0", {miz|forall p. degree (pneg p) = degree p by (REWRITE_TAC [degree] THEN ASM_MESON_TAC
  [Miz3_import_facts.get
     "@binding:Rqe/asym.ml:2211:4:PNEG_NORMALIZE_LENGTH:0"]);
|miz}))]);;
(* }}} *)

let PNEG_SING = prove_by_refinement(
 `!p. (pneg p = [x]) <=> (p = [x])`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:2230:4:PNEG_SING:0", {miz|parameter x be real;
!(p:(real)list).
    ((pneg:(real)list->(real)list) (p:(real)list) = [(x:real)]) =
    (p:(real)list) =
    [(x:real)] [1]
proof
  ((pneg:(real)list->(real)list) [] = [(x:real)]) = [] = [(x:real)] [2]
    by REWRITE_TAC [pneg; pneg_aux];
  !(h:real) (t:(real)list).
      ((pneg:(real)list->(real)list) (t:(real)list) = [(x:real)]) =
      (t:(real)list) =
      [(x:real)]
      ==> ((pneg:(real)list->(real)list)
           ((CONS:real->(real)list->(real)list) (h:real)
           (t:(real)list)) =
           [(x:real)]) =
          (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
          [(x:real)] [3]
  proof
    let h be real;
    let t be (real)list;
    assume ((pneg:(real)list->(real)list) (t:(real)list) = [(x:real)]) =
           (t:(real)list) =
           [(x:real)] [4];
    (pneg:(real)list->(real)list)
    ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
    [(x:real)]
    ==> (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
        [(x:real)] [5]
    proof
      assume (pneg:(real)list->(real)list)
             ((CONS:real->(real)list->(real)list) (h:real)
             (t:(real)list)) =
             [(x:real)] [6];
      (CONS:real->(real)list->(real)list)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real)
        ((real_neg:real->real) ((real_of_num:num->real)1))
       0)
      (h:real))
      ((pneg_aux:num->(real)list->(real)list) ((SUC:num->num) 0)
      (t:(real)list)) =
      [(x:real)]
      ==> (h:real) = (x:real) [7]
      proof
        assume (CONS:real->(real)list->(real)list)
               ((real_mul:real->real->real)
                ((real_pow:real->num->real)
                 ((real_neg:real->real) ((real_of_num:num->real)1))
                0)
               (h:real))
               ((pneg_aux:num->(real)list->(real)list)
                ((SUC:num->num) 0)
               (t:(real)list)) =
               [(x:real)] [8];
        (h:real) = (x:real) /\
        (pneg_aux:num->(real)list->(real)list) ((SUC:num->num) 0)
        (t:(real)list) =
        []
        ==> (h:real) = (x:real) [9]
          by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),4;
        (CONS:real->(real)list->(real)list) (h:real)
        ((pneg_aux:num->(real)list->(real)list) ((SUC:num->num) 0)
        (t:(real)list)) =
        [(x:real)]
        ==> (h:real) = (x:real) [10]
          by MIZ3_HOL_BRANCHES [""] 1 (LIST_SIMP_TAC),4,9;
        (CONS:real->(real)list->(real)list)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
         0)
        (h:real))
        ((pneg_aux:num->(real)list->(real)list) ((SUC:num->num) 0)
        (t:(real)list)) =
        [(x:real)]
        ==> (h:real) = (x:real) [11]
          by MIZ3_HOL_BRANCHES [""] 1 (REAL_SIMP_TAC),4,10;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),4,8,11;
      (h:real) = (x:real) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_ASSUMS [pneg; pneg_aux]),4,6,7;
      (real_mul:real->real->real)
      ((real_pow:real->num->real)
       ((real_neg:real->real) ((real_of_num:num->real)1))
      0)
      (h:real) =
      (x:real) /\
      (pneg_aux:num->(real)list->(real)list) ((SUC:num->num) 0)
      (t:(real)list) =
      []
      ==> (t:(real)list) = [] [13]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [PNEG_AUX_NIL]),4;
      (CONS:real->(real)list->(real)list)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real)
        ((real_neg:real->real) ((real_of_num:num->real)1))
       0)
      (h:real))
      ((pneg_aux:num->(real)list->(real)list) ((SUC:num->num) 0)
      (t:(real)list)) =
      [(x:real)]
      ==> (t:(real)list) = [] [14]
        by MIZ3_HOL_BRANCHES [""] 1 (LIST_SIMP_TAC),4,13;
      (pneg:(real)list->(real)list)
      ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
      [(x:real)]
      ==> (t:(real)list) = [] [15]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [pneg; pneg_aux]),4,14;
      (t:(real)list) = [] [16]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),4,6,15;
      (h:real) = (x:real) /\ (t:(real)list) = [] [17]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (STRIP_TAC),4,6,12,16;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (LIST_SIMP_TAC),4,6,17;
    (t:(real)list) = []
    ==> (h:real) = (x:real)
    ==> (h:real) = (x:real) /\
        (pneg_aux:num->(real)list->(real)list) ((SUC:num->num) 0)
        (t:(real)list) =
        [] [18]
    proof
      assume (t:(real)list) = [] [19];
      assume (h:real) = (x:real) [20];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [pneg_aux]),4,20,19;
    (h:real) = (x:real) /\ (t:(real)list) = []
    ==> (h:real) = (x:real) /\
        (pneg_aux:num->(real)list->(real)list) ((SUC:num->num) 0)
        (t:(real)list) =
        [] [21] by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,18;
    (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
    [(x:real)]
    ==> (CONS:real->(real)list->(real)list) (h:real)
        ((pneg_aux:num->(real)list->(real)list) ((SUC:num->num) 0)
        (t:(real)list)) =
        [(x:real)] [22] by MIZ3_HOL_BRANCHES [""] 1 (LIST_SIMP_TAC),4,21;
    (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
    [(x:real)]
    ==> (CONS:real->(real)list->(real)list)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
         0)
        (h:real))
        ((pneg_aux:num->(real)list->(real)list) ((SUC:num->num) 0)
        (t:(real)list)) =
        [(x:real)] [23] by MIZ3_HOL_BRANCHES [""] 1 (REAL_SIMP_TAC),4,22;
    (CONS:real->(real)list->(real)list) (h:real) (t:(real)list) =
    [(x:real)]
    ==> (pneg:(real)list->(real)list)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
        [(x:real)] [24]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [pneg; pneg_aux]),4,23;
  qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),4,5,24;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}))]);;
(* }}} *)

let PNEG_NONCONSTANT = prove_by_refinement(
 `!p. nonconstant (pneg p) = nonconstant p`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:2257:4:PNEG_NONCONSTANT:0", {miz|!(p:(real)list).
    (nonconstant:(real)list->bool)
    ((pneg:(real)list->(real)list) (p:(real)list)) =
    (nonconstant:(real)list->bool) (p:(real)list) [1]
proof
  !(p:(real)list).
      ((normal:(real)list->bool)
       ((pneg:(real)list->(real)list) (p:(real)list)) /\
       (!(x:real).
            ~((pneg:(real)list->(real)list) (p:(real)list) =
              [(x:real)]))) =
      ((normal:(real)list->bool) (p:(real)list) /\
       (!(x:real). ~((p:(real)list) = [(x:real)]))) [2]
  proof
    let p be (real)list;
    (!(x:real).
         ~((pneg:(real)list->(real)list) (p:(real)list) = [(x:real)]))
    ==> (normal:(real)list->bool)
        ((pneg:(real)list->(real)list) (p:(real)list))
    ==> (normal:(real)list->bool) (p:(real)list) [3]
    proof
      assume !(x:real).
                 ~((pneg:(real)list->(real)list) (p:(real)list) =
                   [(x:real)]) [4];
      assume (normal:(real)list->bool)
             ((pneg:(real)list->(real)list) (p:(real)list)) [5];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [NORMAL_PNEG]),5,4;
    !(x:real).
        (p:(real)list) = [(x:real)]
        ==> (!(x:real).
                 ~((pneg:(real)list->(real)list) (p:(real)list) =
                   [(x:real)]))
        ==> (normal:(real)list->bool)
            ((pneg:(real)list->(real)list) (p:(real)list))
        ==> (F:bool) [6]
    proof
      let x be real;
      assume (p:(real)list) = [(x:real)] [7];
      assume !(x:real).
                 ~((pneg:(real)list->(real)list) (p:(real)list) =
                   [(x:real)]) [8];
      assume (normal:(real)list->bool)
             ((pneg:(real)list->(real)list) (p:(real)list)) [9];
      (!(x':real).
           ~((pneg:(real)list->(real)list) [(x:real)] = [(x':real)]))
      ==> (normal:(real)list->bool)
          ((pneg:(real)list->(real)list) [(x:real)])
      ==> (F:bool) [10]
      proof
        assume !(x':real).
                   ~((pneg:(real)list->(real)list) [(x:real)] =
                     [(x':real)]) [11];
        assume (normal:(real)list->bool)
               ((pneg:(real)list->(real)list) [(x:real)]) [12];
        (!(x':real).
             ~([(real_mul:real->real->real)
                ((real_pow:real->num->real)
                 ((real_neg:real->real) ((real_of_num:num->real)1))
                0)
                (x:real)] =
               [(x':real)]))
        ==> (normal:(real)list->bool)
            [(real_mul:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             0)
             (x:real)]
        ==> (F:bool) [13]
        proof
          assume !(x':real).
                     ~([(real_mul:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_neg:real->real)
                         ((real_of_num:num->real)1))
                        0)
                        (x:real)] =
                       [(x':real)]) [14];
          assume (normal:(real)list->bool)
                 [(real_mul:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_neg:real->real) ((real_of_num:num->real)1))
                  0)
                  (x:real)] [15];
          ~(!(x':real). ~([(x:real)] = [(x':real)])) [16]
            by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),15;
          (!(x':real).
               ~([(real_mul:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_neg:real->real) ((real_of_num:num->real)1))
                  0)
                  (x:real)] =
                 [(x':real)]))
          ==> (F:bool) [17]
            by MIZ3_HOL_BRANCHES [""] 1 (REAL_SIMP_TAC),15,16;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),15,14,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_ASSUMS [pneg; pneg_aux]),12,11,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM ((o) REWRITE_ASSUMS list)),9,8,7,10;
    (normal:(real)list->bool)
    ((pneg:(real)list->(real)list) (p:(real)list)) /\
    (!(x:real).
         ~((pneg:(real)list->(real)list) (p:(real)list) = [(x:real)]))
    ==> (normal:(real)list->bool) (p:(real)list) /\
        (!(x:real). ~((p:(real)list) = [(x:real)])) [18]
      by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),3,6;
    (!(x:real). ~((p:(real)list) = [(x:real)]))
    ==> (normal:(real)list->bool) (p:(real)list)
    ==> (normal:(real)list->bool)
        ((pneg:(real)list->(real)list) (p:(real)list)) [19]
    proof
      assume !(x:real). ~((p:(real)list) = [(x:real)]) [20];
      assume (normal:(real)list->bool) (p:(real)list) [21];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [NORMAL_PNEG]),21,20;
    !(x:real).
        (pneg:(real)list->(real)list) (p:(real)list) = [(x:real)]
        ==> (!(x:real). ~((p:(real)list) = [(x:real)]))
        ==> (normal:(real)list->bool) (p:(real)list)
        ==> (F:bool) [22]
    proof
      let x be real;
      assume (pneg:(real)list->(real)list) (p:(real)list) = [(x:real)] [23];
      assume !(x:real). ~((p:(real)list) = [(x:real)]) [24];
      assume (normal:(real)list->bool) (p:(real)list) [25];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [PNEG_SING]),25,24,23;
    (normal:(real)list->bool) (p:(real)list) /\
    (!(x:real). ~((p:(real)list) = [(x:real)]))
    ==> (normal:(real)list->bool)
        ((pneg:(real)list->(real)list) (p:(real)list)) /\
        (!(x:real).
             ~((pneg:(real)list->(real)list) (p:(real)list) =
               [(x:real)])) [26]
      by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),19,22;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),18,26;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nonconstant]),2;
|miz}))]);;
(* }}} *)

let LAST_UNBB_EVEN_NEG = prove_by_refinement(
 `!p. nonconstant p /\ EVEN (degree p) /\ LAST p < &0 ==>
       mono_unbounded_below (\n. poly p (-- &n))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:2276:4:LAST_UNBB_EVEN_NEG:0", {miz|forall p.
    nonconstant p /\ EVEN (degree p) /\ LAST p < &0
    ==> mono_unbounded_below (\n. poly p (-- &n))
proof
  let p be (real)list;
  assume nonconstant p /\ EVEN (degree p) /\ LAST p < &0 [hyp];
  nonconstant p [part] by MESON_TAC, hyp;
  EVEN (degree p) [part2] by MESON_TAC, hyp;
  LAST p < &0 [part3] by MESON_TAC, hyp;
  mono_unbounded_below (\n. poly (pneg p) (&n)) [sufficient]
  proof
    nonconstant (pneg p) /\ LAST (pneg p) < &0 [sufficient2] by (ASM_REWRITE_TAC [PNEG_NONCONSTANT] THEN ASM_MESON_TAC [POLY_PNEG_LAST; nonconstant]), part, part2, part3;
  qed by MATCH_MP_TAC LAST_UNB_NEG, sufficient2;
qed by REWRITE_TAC [POLY_PNEG], sufficient;
|miz}))]);;
(* }}} *)

let POLY_PNEG_LAST2 = prove_by_refinement(
  `!p. normal p
         ==> (EVEN (degree p) ==> (LAST (pneg p) = LAST p)) /\
             (ODD (degree p) ==> (LAST (pneg p) = -- LAST p))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:2289:4:POLY_PNEG_LAST2:0", {miz|!(p:(real)list). (normal p
==> (EVEN (degree p) ==> LAST (pneg p) = LAST p) /\
    (ODD (degree p) ==> LAST (pneg p) = --LAST p))
proof
  now [first]
    let p be (real)list;
    assume normal p [hyp];
    assume EVEN (degree p) [hyp2];
    thus LAST (pneg p) = LAST p by ASM_MESON_TAC [POLY_PNEG_LAST], hyp, hyp2;
  end;
  now [second]
    let p be (real)list;
    assume normal p [hyp3];
    assume ODD (degree p) [hyp4];
    thus LAST (pneg p) = --LAST p by ASM_MESON_TAC
      [POLY_PNEG_LAST; ARITH_RULE (parse_term "(--x = y) <=> (x = -- y)")], hyp3, hyp4;
  end;
qed by REPEAT STRIP_TAC, first, second;
|miz}))]);;
(* }}} *)

let LAST_UNB_ODD_NEG = prove_by_refinement(
 `!p. nonconstant p /\ ODD (degree p) /\ LAST p < &0 ==>
       mono_unbounded_above (\n. poly p (-- &n))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:2301:4:LAST_UNB_ODD_NEG:0", {miz|!(p:(real)list).
    (nonconstant:(real)list->bool) (p:(real)list) /\
    (ODD:num->bool) ((degree:(real)list->num) (p:(real)list)) /\
    (real_lt:real->real->bool) ((LAST:(real)list->real) (p:(real)list))
    ((real_of_num:num->real)0)
    ==> (mono_unbounded_above:(num->real)->bool)
        (\(n:num).
             (poly:(real)list->real->real) (p:(real)list)
             ((real_neg:real->real) ((real_of_num:num->real)(n:num)))) [1]
proof
  !(p:(real)list).
      (real_lt:real->real->bool)
      ((LAST:(real)list->real) (p:(real)list))
      ((real_of_num:num->real)0)
      ==> (ODD:num->bool) ((degree:(real)list->num) (p:(real)list))
      ==> (nonconstant:(real)list->bool) (p:(real)list)
      ==> (mono_unbounded_above:(num->real)->bool)
          (\(n:num).
               (poly:(real)list->real->real) (p:(real)list)
               ((real_neg:real->real) ((real_of_num:num->real)(n:num)))) [2]
  proof
    let p be (real)list;
    assume (real_lt:real->real->bool)
           ((LAST:(real)list->real) (p:(real)list))
           ((real_of_num:num->real)0) [3];
    assume (ODD:num->bool) ((degree:(real)list->num) (p:(real)list)) [4];
    assume (nonconstant:(real)list->bool) (p:(real)list) [5];
    (LAST:(real)list->real)
    ((pneg:(real)list->(real)list) (p:(real)list)) =
    (real_neg:real->real) ((LAST:(real)list->real) (p:(real)list)) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [POLY_PNEG_LAST2; nonconstant]),5,4,3;
    (real_lt:real->real->bool) ((LAST:(real)list->real) (p:(real)list))
    ((real_of_num:num->real)0)
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_neg:real->real)
        ((LAST:(real)list->real) (p:(real)list))) [7]
      by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),5,4;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((real_neg:real->real) ((LAST:(real)list->real) (p:(real)list))) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM MP_TAC),5,4,3,7;
    (LAST:(real)list->real)
    ((pneg:(real)list->(real)list) (p:(real)list)) =
    (real_neg:real->real) ((LAST:(real)list->real) (p:(real)list))
    ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((LAST:(real)list->real)
        ((pneg:(real)list->(real)list) (p:(real)list))) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),5,4,3,8;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((LAST:(real)list->real)
    ((pneg:(real)list->(real)list) (p:(real)list))) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CLAIM (parse_term "LAST (pneg p) = -- LAST p")),5,4,3,6,9;
    (nonconstant:(real)list->bool)
    ((pneg:(real)list->(real)list) (p:(real)list)) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((LAST:(real)list->real)
    ((pneg:(real)list->(real)list) (p:(real)list))) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [PNEG_NONCONSTANT]),5,4,3,10;
    (mono_unbounded_above:(num->real)->bool)
    (\(n:num).
         (poly:(real)list->real->real)
         ((pneg:(real)list->(real)list) (p:(real)list))
         ((real_of_num:num->real)(n:num))) [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LAST_UNB),5,4,3,11;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [POLY_PNEG]),5,4,3,12;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}))]);;
(* }}} *)

let LAST_UNB_EVEN_POS = prove_by_refinement(
 `!p. nonconstant p /\ EVEN (degree p) /\ &0 < LAST p ==>
       mono_unbounded_above (\n. poly p (-- &n))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:2317:4:LAST_UNB_EVEN_POS:0", {miz|forall p.
    nonconstant p /\ EVEN (degree p) /\ &0 < LAST p
    ==> mono_unbounded_above (\n. poly p (-- &n))
proof
  let p be (real)list;
  assume nonconstant p /\ EVEN (degree p) /\ &0 < LAST p [hyp];
  nonconstant p [part] by MESON_TAC, hyp;
  EVEN (degree p) [part2] by MESON_TAC, hyp;
  &0 < LAST p [part3] by MESON_TAC, hyp;
  mono_unbounded_above (\n. poly (pneg p) (&n)) [sufficient]
  proof
    nonconstant (pneg p) /\ &0 < LAST (pneg p) [sufficient2] by (ASM_REWRITE_TAC [PNEG_NONCONSTANT] THEN ASM_MESON_TAC [POLY_PNEG_LAST2; nonconstant]), part, part2, part3;
  qed by MATCH_MP_TAC LAST_UNB, sufficient2;
qed by REWRITE_TAC [POLY_PNEG], sufficient;
|miz}))]);;
(* }}} *)

let LAST_UNB_ODD_POS = prove_by_refinement(
 `!p. nonconstant p /\ ODD (degree p) /\ &0 < LAST p ==>
       mono_unbounded_below (\n. poly p (-- &n))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:2330:4:LAST_UNB_ODD_POS:0", {miz|!(p:(real)list).
    (nonconstant:(real)list->bool) (p:(real)list) /\
    (ODD:num->bool) ((degree:(real)list->num) (p:(real)list)) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((LAST:(real)list->real) (p:(real)list))
    ==> (mono_unbounded_below:(num->real)->bool)
        (\(n:num).
             (poly:(real)list->real->real) (p:(real)list)
             ((real_neg:real->real) ((real_of_num:num->real)(n:num)))) [1]
proof
  !(p:(real)list).
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((LAST:(real)list->real) (p:(real)list))
      ==> (ODD:num->bool) ((degree:(real)list->num) (p:(real)list))
      ==> (nonconstant:(real)list->bool) (p:(real)list)
      ==> (mono_unbounded_below:(num->real)->bool)
          (\(n:num).
               (poly:(real)list->real->real) (p:(real)list)
               ((real_neg:real->real) ((real_of_num:num->real)(n:num)))) [2]
  proof
    let p be (real)list;
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           ((LAST:(real)list->real) (p:(real)list)) [3];
    assume (ODD:num->bool) ((degree:(real)list->num) (p:(real)list)) [4];
    assume (nonconstant:(real)list->bool) (p:(real)list) [5];
    (LAST:(real)list->real)
    ((pneg:(real)list->(real)list) (p:(real)list)) =
    (real_neg:real->real) ((LAST:(real)list->real) (p:(real)list)) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [POLY_PNEG_LAST2; nonconstant]),5,4,3;
    (real_lt:real->real->bool) ((real_of_num:num->real)0)
    ((LAST:(real)list->real) (p:(real)list))
    ==> (real_lt:real->real->bool)
        ((real_neg:real->real)
        ((LAST:(real)list->real) (p:(real)list)))
        ((real_of_num:num->real)0) [7]
      by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),5,4;
    (real_lt:real->real->bool)
    ((real_neg:real->real) ((LAST:(real)list->real) (p:(real)list)))
    ((real_of_num:num->real)0) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM MP_TAC),5,4,3,7;
    (LAST:(real)list->real)
    ((pneg:(real)list->(real)list) (p:(real)list)) =
    (real_neg:real->real) ((LAST:(real)list->real) (p:(real)list))
    ==> (real_lt:real->real->bool)
        ((LAST:(real)list->real)
        ((pneg:(real)list->(real)list) (p:(real)list)))
        ((real_of_num:num->real)0) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),5,4,3,8;
    (real_lt:real->real->bool)
    ((LAST:(real)list->real)
    ((pneg:(real)list->(real)list) (p:(real)list)))
    ((real_of_num:num->real)0) [10]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CLAIM (parse_term "LAST (pneg p) = -- LAST p")),5,4,3,6,9;
    (nonconstant:(real)list->bool)
    ((pneg:(real)list->(real)list) (p:(real)list)) /\
    (real_lt:real->real->bool)
    ((LAST:(real)list->real)
    ((pneg:(real)list->(real)list) (p:(real)list)))
    ((real_of_num:num->real)0) [11]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [PNEG_NONCONSTANT]),5,4,3,10;
    (mono_unbounded_below:(num->real)->bool)
    (\(n:num).
         (poly:(real)list->real->real)
         ((pneg:(real)list->(real)list) (p:(real)list))
         ((real_of_num:num->real)(n:num))) [12]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LAST_UNB_NEG),5,4,3,11;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [POLY_PNEG]),5,4,3,12;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}))]);;
(* }}} *)

let PNEG_NORMALIZE_LENGTH = prove_by_refinement(
 `!p n. LENGTH (normalize (pneg p)) = LENGTH (normalize p)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:2346:4:PNEG_NORMALIZE_LENGTH:0", {miz|forall p (n:?183218).
    LENGTH (normalize (pneg p)) = LENGTH (normalize p)
proof
  forall (n:?183218).
      LENGTH (normalize (pneg [])) = LENGTH (normalize []) [base] by REWRITE_TAC [pneg];
  now [step]
    let h be real;
    let t be (real)list;
    assume forall (n:?183218). LENGTH (normalize (pneg t)) = LENGTH (normalize t) [hyp];
    thus forall (n:?183218).
        LENGTH (normalize (pneg (CONS h t))) =
        LENGTH (normalize (CONS h t)) by ASM_MESON_TAC [PNEG_AUX_NORMALIZE_LENGTH; pneg; pneg_aux], hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))]);;
(* }}} *)

let POLY_DIFF_AUX_NORMAL = prove_by_refinement(
 `!p n. ~(n = 0) ==> (normal p = normal (poly_diff_aux n p))`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/asym.ml:2356:4:POLY_DIFF_AUX_NORMAL:0", {miz|!(p:(real)list) (n:num).
    ~((n:num) = 0)
    ==> (normal:(real)list->bool) (p:(real)list) =
        (normal:(real)list->bool)
        ((poly_diff_aux:num->(real)list->(real)list) (n:num)
        (p:(real)list)) [1]
proof
  !(n:num).
      ~((n:num) = 0)
      ==> (normal:(real)list->bool) [] =
          (normal:(real)list->bool)
          ((poly_diff_aux:num->(real)list->(real)list) (n:num) []) [2]
    by REWRITE_TAC [normal; poly_diff_aux];
  !(h:real) (t:(real)list).
      (!(n:num).
           ~((n:num) = 0)
           ==> (normal:(real)list->bool) (t:(real)list) =
               (normal:(real)list->bool)
               ((poly_diff_aux:num->(real)list->(real)list) (n:num)
               (t:(real)list)))
      ==> (!(n:num).
               ~((n:num) = 0)
               ==> (normal:(real)list->bool)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)) =
                   (normal:(real)list->bool)
                   ((poly_diff_aux:num->(real)list->(real)list) (n:num)
                   ((CONS:real->(real)list->(real)list) (h:real)
                   (t:(real)list)))) [3]
  proof
    let h be real;
    let t be (real)list;
    assume !(n:num).
               ~((n:num) = 0)
               ==> (normal:(real)list->bool) (t:(real)list) =
                   (normal:(real)list->bool)
                   ((poly_diff_aux:num->(real)list->(real)list) (n:num)
                   (t:(real)list)) [4];
    !(n:num).
        ~((n:num) = 0)
        ==> (normal:(real)list->bool)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list)) =
            (normal:(real)list->bool)
            ((poly_diff_aux:num->(real)list->(real)list) (n:num)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list))) [5]
    proof
      let n be num;
      assume ~((n:num) = 0) [6];
      (t:(real)list) = []
      ==> (normal:(real)list->bool)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
          (normal:(real)list->bool)
          ((CONS:real->(real)list->(real)list)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
           (h:real))
          ((poly_diff_aux:num->(real)list->(real)list)
           ((SUC:num->num) (n:num))
          (t:(real)list))) [7]
      proof
        assume (t:(real)list) = [] [8];
        ~([(h:real)] = [])
        ==> (normalize:(real)list->(real)list) [(h:real)] = [(h:real)]
        ==> (normalize:(real)list->(real)list)
            [(real_mul:real->real->real)
             ((real_of_num:num->real)(n:num))
             (h:real)] =
            [(real_mul:real->real->real)
             ((real_of_num:num->real)(n:num))
             (h:real)] [9]
        proof
          assume ~([(h:real)] = []) [10];
          assume (normalize:(real)list->(real)list) [(h:real)] =
                 [(h:real)] [11];
          (real_mul:real->real->real) ((real_of_num:num->real)(n:num))
          (h:real) =
          (real_of_num:num->real)0
          ==> [] =
              [(real_mul:real->real->real)
               ((real_of_num:num->real)(n:num))
               (h:real)] [12]
          proof
            assume (real_mul:real->real->real)
                   ((real_of_num:num->real)(n:num))
                   (h:real) =
                   (real_of_num:num->real)0 [13];
            ~((h:real) = (real_of_num:num->real)0) [14]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [normal; normalize]),4,6,8,11,10,13;
            ~((h:real) = (real_of_num:num->real)0)
            ==> [] =
                [(real_mul:real->real->real)
                 ((real_of_num:num->real)(n:num))
                 (h:real)] [15]
            proof
              assume ~((h:real) = (real_of_num:num->real)0) [16];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_ENTIRE; REAL_INJ]),4,6,8,11,10,13,16;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CLAIM (parse_term "~(h = &0)")),4,6,8,11,10,13,14,15;
          ~((real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
            (h:real) =
            (real_of_num:num->real)0)
          ==> [(real_mul:real->real->real)
               ((real_of_num:num->real)(n:num))
               (h:real)] =
              [(real_mul:real->real->real)
               ((real_of_num:num->real)(n:num))
               (h:real)] [17]
          proof
            assume ~((real_mul:real->real->real)
                     ((real_of_num:num->real)(n:num))
                     (h:real) =
                     (real_of_num:num->real)0) [18];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,6,8,11,10,18;
          (if (real_mul:real->real->real)
              ((real_of_num:num->real)(n:num))
              (h:real) =
              (real_of_num:num->real)0
           then []
           else [(real_mul:real->real->real)
                 ((real_of_num:num->real)(n:num))
                 (h:real)]) =
          [(real_mul:real->real->real) ((real_of_num:num->real)(n:num))
           (h:real)] [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),4,6,8,11,10,12,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [normalize]),4,6,8,11,10,19;
        [(real_mul:real->real->real) ((real_of_num:num->real)(n:num))
         (h:real)] =
        []
        ==> ~([(h:real)] = [])
        ==> (normalize:(real)list->(real)list) [(h:real)] = [(h:real)]
        ==> (F:bool) [20]
        proof
          assume [(real_mul:real->real->real)
                  ((real_of_num:num->real)(n:num))
                  (h:real)] =
                 [] [21];
          assume ~([(h:real)] = []) [22];
          assume (normalize:(real)list->(real)list) [(h:real)] =
                 [(h:real)] [23];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NOT_CONS_NIL]),4,6,8,23,22,21;
        (normalize:(real)list->(real)list) [(h:real)] = [(h:real)] /\
        ~([(h:real)] = [])
        ==> (normalize:(real)list->(real)list)
            [(real_mul:real->real->real)
             ((real_of_num:num->real)(n:num))
             (h:real)] =
            [(real_mul:real->real->real)
             ((real_of_num:num->real)(n:num))
             (h:real)] /\
            ~([(real_mul:real->real->real)
               ((real_of_num:num->real)(n:num))
               (h:real)] =
              []) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (REPEAT STRIP_TAC),4,6,8,9,20;
        ~([(real_mul:real->real->real) ((real_of_num:num->real)(n:num))
           (h:real)] =
          [])
        ==> (normalize:(real)list->(real)list)
            [(real_mul:real->real->real)
             ((real_of_num:num->real)(n:num))
             (h:real)] =
            [(real_mul:real->real->real)
             ((real_of_num:num->real)(n:num))
             (h:real)]
        ==> (normalize:(real)list->(real)list) [(h:real)] = [(h:real)] /\
            ~([(h:real)] = []) [25]
        proof
          assume ~([(real_mul:real->real->real)
                    ((real_of_num:num->real)(n:num))
                    (h:real)] =
                   []) [26];
          assume (normalize:(real)list->(real)list)
                 [(real_mul:real->real->real)
                  ((real_of_num:num->real)(n:num))
                  (h:real)] =
                 [(real_mul:real->real->real)
                  ((real_of_num:num->real)(n:num))
                  (h:real)] [27];
          ~((real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
            (h:real) =
            (real_of_num:num->real)0) [28]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [normalize]),4,6,8,27,26;
          ~((real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
            (h:real) =
            (real_of_num:num->real)0)
          ==> ~((h:real) = (real_of_num:num->real)0) [29]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_ENTIRE; REAL_INJ; normalize]),4,6,8,27,26;
          ~((h:real) = (real_of_num:num->real)0) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CLAIM (parse_term "~(&n * h = &0)")),4,6,8,27,26,28,29;
          (normalize:(real)list->(real)list) [(h:real)] = [(h:real)] [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [NORMALIZE_SING]),4,6,8,27,26,30;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [NOT_CONS_NIL]),4,6,8,27,26,31;
        (normalize:(real)list->(real)list)
        [(real_mul:real->real->real) ((real_of_num:num->real)(n:num))
         (h:real)] =
        [(real_mul:real->real->real) ((real_of_num:num->real)(n:num))
         (h:real)] /\
        ~([(real_mul:real->real->real) ((real_of_num:num->real)(n:num))
           (h:real)] =
          [])
        ==> (normalize:(real)list->(real)list) [(h:real)] = [(h:real)] /\
            ~([(h:real)] = []) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),4,6,8,25;
        ((normalize:(real)list->(real)list) [(h:real)] = [(h:real)] /\
         ~([(h:real)] = [])) =
        ((normalize:(real)list->(real)list)
         [(real_mul:real->real->real) ((real_of_num:num->real)(n:num))
          (h:real)] =
         [(real_mul:real->real->real) ((real_of_num:num->real)(n:num))
          (h:real)] /\
         ~([(real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
            (h:real)] =
           [])) [33]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),4,6,8,24,32;
        (normal:(real)list->bool) [(h:real)] =
        (normal:(real)list->bool)
        [(real_mul:real->real->real) ((real_of_num:num->real)(n:num))
         (h:real)] [34]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [normal]),4,6,8,33;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [poly_diff_aux]),4,6,8,34;
      ~((t:(real)list) = [])
      ==> (normal:(real)list->bool)
          ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
          (normal:(real)list->bool)
          ((CONS:real->(real)list->(real)list)
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
           (h:real))
          ((poly_diff_aux:num->(real)list->(real)list)
           ((SUC:num->num) (n:num))
          (t:(real)list))) [35]
      proof
        assume ~((t:(real)list) = []) [36];
        (normal:(real)list->bool)
        ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list))
        ==> (normal:(real)list->bool)
            ((CONS:real->(real)list->(real)list)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(n:num))
             (h:real))
            ((poly_diff_aux:num->(real)list->(real)list)
             ((SUC:num->num) (n:num))
            (t:(real)list))) [37]
        proof
          assume (normal:(real)list->bool)
                 ((CONS:real->(real)list->(real)list) (h:real)
                 (t:(real)list)) [38];
          (normal:(real)list->bool) (t:(real)list) [39]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [NORMAL_TAIL]),4,6,36,38;
          (normal:(real)list->bool) (t:(real)list)
          ==> (normal:(real)list->bool)
              ((CONS:real->(real)list->(real)list)
               ((real_mul:real->real->real)
                ((real_of_num:num->real)(n:num))
               (h:real))
              ((poly_diff_aux:num->(real)list->(real)list)
               ((SUC:num->num) (n:num))
              (t:(real)list))) [40]
          proof
            assume (normal:(real)list->bool) (t:(real)list) [41];
            (normal:(real)list->bool)
            ((poly_diff_aux:num->(real)list->(real)list)
             ((SUC:num->num) (n:num))
            (t:(real)list)) [42]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "~(SUC x = 0)")]),4,6,36,38,41;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NORMAL_CONS),4,6,36,38,41,42;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CLAIM (parse_term "normal t")),4,6,36,38,39,40;
        (normal:(real)list->bool)
        ((CONS:real->(real)list->(real)list)
         ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
         (h:real))
        ((poly_diff_aux:num->(real)list->(real)list)
         ((SUC:num->num) (n:num))
        (t:(real)list)))
        ==> (normal:(real)list->bool)
            ((CONS:real->(real)list->(real)list) (h:real)
            (t:(real)list)) [43]
        proof
          assume (normal:(real)list->bool)
                 ((CONS:real->(real)list->(real)list)
                  ((real_mul:real->real->real)
                   ((real_of_num:num->real)(n:num))
                  (h:real))
                 ((poly_diff_aux:num->(real)list->(real)list)
                  ((SUC:num->num) (n:num))
                 (t:(real)list))) [44];
          (normal:(real)list->bool) (t:(real)list) =
          (normal:(real)list->bool)
          ((poly_diff_aux:num->(real)list->(real)list)
           ((SUC:num->num) (n:num))
          (t:(real)list))
          ==> (normal:(real)list->bool) (t:(real)list) [45]
          proof
            assume (normal:(real)list->bool) (t:(real)list) =
                   (normal:(real)list->bool)
                   ((poly_diff_aux:num->(real)list->(real)list)
                    ((SUC:num->num) (n:num))
                   (t:(real)list)) [46];
            ~((poly_diff_aux:num->(real)list->(real)list)
              ((SUC:num->num) (n:num))
              (t:(real)list) =
              []) [47]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [poly_diff_aux; NOT_CONS_NIL; list_CASES]),4,6,36,44,46;
            ~((poly_diff_aux:num->(real)list->(real)list)
              ((SUC:num->num) (n:num))
              (t:(real)list) =
              []) /\
            (normal:(real)list->bool)
            ((CONS:real->(real)list->(real)list)
             ((real_mul:real->real->real)
              ((real_of_num:num->real)(n:num))
             (h:real))
            ((poly_diff_aux:num->(real)list->(real)list)
             ((SUC:num->num) (n:num))
            (t:(real)list))) [48]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,6,36,44,46,47;
            ?(h:real).
                ~((poly_diff_aux:num->(real)list->(real)list)
                  ((SUC:num->num) (n:num))
                  (t:(real)list) =
                  []) /\
                (normal:(real)list->bool)
                ((CONS:real->(real)list->(real)list) (h:real)
                ((poly_diff_aux:num->(real)list->(real)list)
                 ((SUC:num->num) (n:num))
                (t:(real)list))) [49]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "&n * h")),4,6,36,44,46,48;
            (normal:(real)list->bool)
            ((poly_diff_aux:num->(real)list->(real)list)
             ((SUC:num->num) (n:num))
            (t:(real)list)) [50]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NORMAL_TAIL),4,6,36,44,46,49;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,6,36,44,46,50;
          ~((SUC:num->num) (n:num) = 0)
          ==> (normal:(real)list->bool) (t:(real)list) [51]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (fun x -> FIRST_ASSUM (fun y -> MP_TAC (MATCH_MP y x)))),4,6,36,44,45;
          (normal:(real)list->bool) (t:(real)list) [52]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (ARITH_RULE (parse_term "~(SUC n = 0)"))),4,6,36,44,51;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC NORMAL_CONS),4,6,36,44,52;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (EQ_TAC),4,6,36,37,43;
      (normal:(real)list->bool)
      ((CONS:real->(real)list->(real)list) (h:real) (t:(real)list)) =
      (normal:(real)list->bool)
      ((CONS:real->(real)list->(real)list)
       ((real_mul:real->real->real) ((real_of_num:num->real)(n:num))
       (h:real))
      ((poly_diff_aux:num->(real)list->(real)list)
       ((SUC:num->num) (n:num))
      (t:(real)list))) [53]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (CASES_ON (parse_term "t = []")),4,6,7,35;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [poly_diff_aux]),4,6,53;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),4,5;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}))]);;

(* }}} *)

let POLY_DIFF_NORMAL = prove_by_refinement(
 `!p. nonconstant p ==> normal (poly_diff p)`,
(* {{{ Proof *)

[
  LIST_INDUCT_TAC;
  ASM_MESON_TAC[normal;poly_diff;poly_diff_aux;POLY_DIFF_AUX_NORMAL;ARITH_RULE `~(1 = 0)`;nonconstant;];
  REWRITE_TAC[poly_diff;NOT_CONS_NIL;TL];
  REWRITE_TAC[nonconstant];
  STRIP_TAC;
  CLAIM `normal t`;
  MATCH_MP_TAC NORMAL_TAIL;
  EXISTS_TAC `h:real`;
  ASM_MESON_TAC[normal];
  STRIP_TAC;
  ASM_MESON_TAC[normal;poly_diff;poly_diff_aux;POLY_DIFF_AUX_NORMAL;ARITH_RULE `~(1 = 0)`];
]);;

(* }}} *)

let POLY_DIFF_AUX_NORMAL2 = prove_by_refinement(
 `!p n. ~(n = 0) ==> (normal (poly_diff_aux n p) <=> normal p)`,
(* {{{ Proof *)
[MESON_TAC[POLY_DIFF_AUX_NORMAL]]);;
(* }}} *)

let POLY_DIFF_AUX_DEGREE = prove_by_refinement(
 `!p m n. ~(n = 0) /\ ~(m = 0) /\ normal p ==>
    (degree (poly_diff_aux n p) = degree (poly_diff_aux m p))`,
(* {{{ Proof *)
[
  LIST_INDUCT_TAC;
  REWRITE_TAC[poly_diff_aux];
  REPEAT STRIP_TAC;
  REWRITE_TAC[poly_diff_aux];
  CASES_ON `t = []`;
  ASM_REWRITE_TAC[poly_diff_aux;DEGREE_SING];
  CLAIM `normal (poly_diff_aux (SUC n) t)`;
  ASM_SIMP_TAC[POLY_DIFF_AUX_NORMAL2;NOT_SUC];
  MATCH_MP_TAC NORMAL_TAIL;
  ASM_REWRITE_TAC[];
  EXISTS_TAC `h:real`;
  ASM_REWRITE_TAC[];
  STRIP_TAC;
  CLAIM `normal (poly_diff_aux (SUC m) t)`;
  ASM_SIMP_TAC[POLY_DIFF_AUX_NORMAL2;NOT_SUC];
  MATCH_MP_TAC NORMAL_TAIL;
  ASM_REWRITE_TAC[];
  EXISTS_TAC `h:real`;
  ASM_REWRITE_TAC[];
  STRIP_TAC;
  ASM_SIMP_TAC[DEGREE_CONS];
  AP_TERM_TAC;
  FIRST_ASSUM MATCH_MP_TAC;
  STRIP_TAC;
  ARITH_TAC;
  STRIP_TAC;
  ARITH_TAC;
  MATCH_MP_TAC NORMAL_TAIL;
  ASM_MESON_TAC[];
]);;
(* }}} *)

let poly_diff_aux_odd = prove_by_refinement(
 `!p n. nonconstant p ==>
  (EVEN (degree p) = EVEN (degree (poly_diff_aux n p))) /\
  (ODD (degree p) = ODD (degree (poly_diff_aux n p)))`,
(* {{{ Proof *)
[
  LIST_INDUCT_TAC;
  REWRITE_TAC[normal;nonconstant;];
  STRIP_TAC;
  DISCH_THEN (fun x -> ASSUME_TAC x THEN MP_TAC x);
  REWRITE_TAC[nonconstant];
  STRIP_TAC;
  CASES_ON `t = []`;
  ASM_MESON_TAC[nonconstant;normal];
  REWRITE_TAC[poly_diff_aux];
  CLAIM `normal t`;
  ASM_MESON_TAC[NORMAL_TAIL];
  STRIP_TAC;
  CLAIM `normal (poly_diff_aux (SUC n) t)`;
  ASM_MESON_TAC[nonconstant;normal;POLY_DIFF_AUX_NORMAL;NOT_SUC];
  STRIP_TAC;
  CASES_ON `?x. t = [x]`;
  POP_ASSUM MP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
  CLAIM `~(x = &0)`;
  ASM_MESON_TAC[normal;normalize];
  STRIP_TAC;
  CLAIM `degree [h; x] = 1`;
  CLAIM `normalize [h; x] = [h; x]`;
  ASM_MESON_TAC[normal];
  DISCH_THEN SUBST1_TAC;
  CLAIM `LENGTH [h; x] = 2`;
  ASM_MESON_TAC[LENGTH_PAIR];
  STRIP_TAC;
  REWRITE_TAC[degree];
  CLAIM `normal [h; x]`;
  ASM_MESON_TAC[normal;normalize];
  DISCH_THEN (fun x -> ASSUME_TAC x THEN MP_TAC x);
  REWRITE_TAC[normal];
  STRIP_TAC;
  ASM_REWRITE_TAC[];
  ARITH_TAC;
  STRIP_TAC;
  ASM_REWRITE_TAC[poly_diff_aux;];
  CLAIM `~(&(SUC n) * x = &0)`;
  ASM_MESON_TAC[normal;normalize;REAL_ENTIRE;ARITH_RULE `~(SUC n = 0)`;REAL_INJ];
  STRIP_TAC;
  CLAIM `degree [&n * h; &(SUC n) * x] = 1`;
  REWRITE_TAC[degree];
  ASM_REWRITE_TAC[normalize;NOT_CONS_NIL;LENGTH;];
  ARITH_TAC;
  STRIP_TAC;
  ASM_REWRITE_TAC[];
  ASM_SIMP_TAC[DEGREE_CONS];
  CLAIM `nonconstant t`;
  ASM_MESON_TAC[nonconstant];
  STRIP_TAC;
  ONCE_REWRITE_TAC[ADD_SYM];
  REWRITE_TAC[GSYM ADD1];
  ASM_SIMP_TAC[EVEN;ODD];
  ASM_MESON_TAC[POLY_DIFF_AUX_DEGREE];
]);;
(* }}} *)

let poly_diff_parity = prove_by_refinement(
 `!p n. nonconstant p ==>
  (EVEN (degree p) = ODD (degree (poly_diff p))) /\
  (ODD (degree p) = EVEN (degree (poly_diff p)))`,
(* {{{ Proof *)
[
  LIST_INDUCT_TAC;
  REWRITE_TAC[nonconstant;normal];
  STRIP_TAC;
  DISCH_ASS;
  REWRITE_TAC[nonconstant];
  STRIP_TAC;
  REWRITE_TAC[poly_diff];
  LIST_SIMP_TAC;
  CLAIM `~(1 = 0)`;
  ARITH_TAC;
  STRIP_TAC;
  CLAIM `normal t`;
  MATCH_MP_TAC NORMAL_TAIL;
  ASM_MESON_TAC[nonconstant;normal];
  STRIP_TAC;
  ASM_SIMP_TAC[DEGREE_CONS];
  CASES_ON `?x. t = [x]`;
  POP_ASSUM MP_TAC THEN STRIP_TAC;
  CLAIM `~(x = &0)`;
  ASM_MESON_TAC[normal;normalize];
  STRIP_TAC;
  ASM_REWRITE_TAC[poly_diff_aux;DEGREE_SING;degree;normalize;LENGTH;NOT_CONS_NIL;];
  CLAIM `~(&1 * x = &0)`;
  ASM_MESON_TAC[REAL_ENTIRE;ARITH_RULE `~(&1 = &0)`];
  STRIP_TAC;
  ASM_REWRITE_TAC[LENGTH];
  REWRITE_TAC[ARITH_RULE `1 + x = SUC x`];
  ASM_MESON_TAC[EVEN;ODD;NOT_EVEN;NOT_ODD;];
  CLAIM `nonconstant t`;
  ASM_MESON_TAC[nonconstant];
  DISCH_ASS;
  DISCH_THEN (fun x -> REWRITE_ASSUMS[x] THEN ASSUME_TAC x);
  ONCE_REWRITE_TAC[ADD_SYM];
  REWRITE_TAC[GSYM ADD1;EVEN;ODD];
  CLAIM `?h' t'. t = CONS h' t'`;
  ASM_MESON_TAC[nonconstant;normal;list_CASES];
  STRIP_TAC;
  POP_ASSUM (fun x -> REWRITE_ASSUMS [x] THEN REWRITE_TAC[x] THEN ASSUME_TAC x);
  REWRITE_ASSUMS[poly_diff;NOT_CONS_NIL;TL];
  REWRITE_TAC[poly_diff_aux];
  CLAIM `normal t'`;
  ASM_MESON_TAC[nonconstant;NORMAL_TAIL;normal];
  STRIP_TAC;
  CLAIM `normal (poly_diff_aux (SUC 1) t')`;
  ASM_MESON_TAC[POLY_DIFF_AUX_NORMAL2;NOT_SUC];
  STRIP_TAC;
  ASM_SIMP_TAC[DEGREE_CONS];
  ONCE_REWRITE_TAC[ADD_SYM];
  REWRITE_TAC[GSYM ADD1;EVEN;ODD];
  CLAIM `normal (poly_diff_aux 1 t')`;
  ASM_MESON_TAC[POLY_DIFF_AUX_NORMAL2;ONE;NOT_SUC];
  STRIP_TAC;
  ASM_MESON_TAC[POLY_DIFF_AUX_DEGREE;ONE;NOT_SUC];
]);;
(* }}} *)

let poly_diff_parity2 = prove_by_refinement(
 `!p n. nonconstant p ==>
  (ODD (degree (poly_diff p)) = EVEN (degree p)) /\
  (EVEN (degree (poly_diff p)) = ODD (degree p))`,
(* {{{ Proof *)
[MESON_TAC[poly_diff_parity]]);;
(* }}} *)

let normal_nonconstant = prove_by_refinement(
 `!p. normal p /\ 0 < degree p ==> nonconstant p`,
(* {{{ Proof *)
[
  REWRITE_TAC[nonconstant];
  ASM_MESON_TAC[DEGREE_SING;LT_REFL];
]);;
(* }}} *)

let nmax_le = prove_by_refinement(
 `!n m. n <= nmax n m /\ m <= nmax n m`,
(* {{{ Proof *)
[
  REWRITE_TAC[nmax];
  REPEAT STRIP_TAC;
  COND_CASES_TAC;
  ARITH_TAC;
  ARITH_TAC;
]);;
(* }}} *)

let POLY_DIFF_UP_LEFT = prove_by_refinement(
 `!p. nonconstant p /\ (?X. !x. x < X ==> poly (poly_diff p) x < &0) ==>
   (?Y. !y. y < Y ==> &0 < poly p y)`,
(* {{{ Proof *)
[
  REPEAT STRIP_TAC;
  CLAIM `mono_unbounded_above (\n. poly p (-- &n))`;
  REWRITE_TAC[POLY_PNEG];
  DISJ_CASES_TAC (ISPEC `degree p` EVEN_OR_ODD);
  MATCH_MP_TAC mua_quotient_limit;
  EXISTS_TAC `&1`;
  EXISTS_TAC `(\n. LAST (pneg p) * &n pow degree (pneg p))`;
  REPEAT STRIP_TAC;
  REAL_ARITH_TAC;
  BETA_TAC;
  MATCH_MP_TAC LIM_POLY2;
  MATCH_EQ_MP_TAC NORMAL_PNEG;
  ASM_MESON_TAC[nonconstant];
  MATCH_MP_TAC POW_UNB_CON;
  STRIP_TAC;
  REWRITE_TAC[DEGREE_PNEG];
  REWRITE_TAC[degree];
  CLAIM `normalize p = p`;
  ASM_MESON_TAC[nonconstant;normal];
  DISCH_THEN SUBST1_TAC;
  CLAIM `~(LENGTH p = 0)`;
  ASM_MESON_TAC[nonconstant;normal;LENGTH_NZ;LENGTH_0;degree];
  STRIP_TAC;
  CLAIM `~(LENGTH p = 1)`;
  ASM_MESON_TAC[nonconstant;normal;LENGTH_NZ;LENGTH_1;degree];
  POP_ASSUM MP_TAC THEN ARITH_TAC;
  (* save *)
  CLAIM `LAST (pneg p) = LAST p`;
  ASM_MESON_TAC[GSYM POLY_PNEG_LAST;nonconstant;];
  DISCH_THEN SUBST1_TAC;
  ONCE_REWRITE_TAC[REAL_ARITH `x < y <=> ~(x = y) /\ ~(y < x)`];
  STRIP_TAC;
  ASM_MESON_TAC[NORMAL_ID;nonconstant];
  STRIP_TAC;
  CLAIM `ODD (degree (poly_diff p))`;
  ASM_SIMP_TAC[poly_diff_parity2];
  STRIP_TAC;
  CLAIM `nonconstant (poly_diff p)`;
  MATCH_MP_TAC normal_nonconstant;
  STRIP_TAC;
  MATCH_MP_TAC NONCONSTANT_DIFF_NORMAL;
  FIRST_ASSUM MATCH_ACCEPT_TAC;
  POP_ASSUM MP_TAC THEN ARITH_TAC;
  STRIP_TAC;
  CLAIM `mono_unbounded_above (\n. poly (poly_diff p) (-- &n))`;
  MATCH_MP_TAC LAST_UNB_ODD_NEG;
  ASM_REWRITE_TAC[];
  ASM_MESON_TAC[POLY_DIFF_LAST_LT];
  REWRITE_TAC[mono_unbounded_above];
  DISCH_THEN (MP_TAC o ISPEC `&0`);
  STRIP_TAC;
  (* save *)
  MP_TAC (ISPEC `-- (X - &1)` REAL_ARCH_SIMPLE);
  DISCH_THEN (X_CHOOSE_TAC `M:num`);
  CLAIM `-- &M <= X - &1`;
  POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
  STRIP_TAC;
  LABEL_ALL_TAC;
  USE_THEN "Z-2" (MP_TAC o ISPEC `nmax M N`);
  STRIP_TAC;
  CLAIM `N <= nmax M N`;
  REWRITE_TAC[nmax_le];
  DISCH_THEN (REWRITE_ASSUMS o list);
  CLAIM `-- &(nmax M N) < X`;
  MATCH_MP_TAC REAL_LET_TRANS;
  EXISTS_TAC `-- &M`;
  STRIP_TAC;
  REWRITE_TAC[nmax];
  REWRITE_TAC[REAL_LE_NEG2; REAL_OF_NUM_LE] THEN ARITH_TAC;
  USE_THEN "Z-0" MP_TAC THEN ARITH_TAC;
  STRIP_TAC;
  ASM_MESON_TAC[ARITH_RULE `~(x < &0 /\ &0 < x)`];
  (* save *)
  REWRITE_TAC[GSYM POLY_PNEG];
  MATCH_MP_TAC LAST_UNB_ODD_NEG;
  ASM_REWRITE_TAC[];
  ASM_SIMP_TAC[GSYM POLY_DIFF_LAST_LT];
  CASES_ON `?x. poly_diff p = [x]`;
  POP_ASSUM MP_TAC THEN STRIP_TAC;
  ASM_REWRITE_TAC[LAST];
  LABEL_ALL_TAC;
  USE_THEN "Z-2" MP_TAC;
  POP_ASSUM (fun x -> REWRITE_TAC[x] THEN ASSUME_TAC x);
  REWRITE_TAC[poly];
  REAL_SIMP_TAC;
  REPEAT STRIP_TAC;
  FIRST_ASSUM MATCH_MP_TAC;
  EXISTS_TAC `X - &1`;
  REAL_ARITH_TAC;
  CLAIM `nonconstant (poly_diff p)`;
  REWRITE_TAC[nonconstant];
  STRIP_TAC;
  MATCH_MP_TAC POLY_DIFF_NORMAL;
  FIRST_ASSUM MATCH_ACCEPT_TAC;
  ASM_MESON_TAC[];
  STRIP_TAC;
  CLAIM `EVEN (degree (poly_diff p))`;
  ASM_MESON_TAC[poly_diff_parity];
  STRIP_TAC;
  ONCE_REWRITE_TAC[ARITH_RULE `x < y <=> ~(y < x) /\ ~(y = x)`];
  REPEAT STRIP_TAC;
  CLAIM `mono_unbounded_above (\n. poly (poly_diff p) (-- (&n)))`;
  MATCH_MP_TAC LAST_UNB_EVEN_POS;
  ASM_REWRITE_TAC[];
  REWRITE_TAC[mono_unbounded_above];
  DISCH_THEN (MP_TAC o ISPEC `&0`);
  STRIP_TAC;
  (* save *)
  MP_TAC (ISPEC `-- (X - &1)` REAL_ARCH_SIMPLE);
  DISCH_THEN (X_CHOOSE_TAC `M:num`);
  CLAIM `-- &M <= X - &1`;
  POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
  STRIP_TAC;
  LABEL_ALL_TAC;
  USE_THEN "Z-2" (MP_TAC o ISPEC `nmax M N`);
  STRIP_TAC;
  CLAIM `N <= nmax M N`;
  REWRITE_TAC[nmax_le];
  DISCH_THEN (REWRITE_ASSUMS o list);
  CLAIM `-- &(nmax M N) < X`;
  MATCH_MP_TAC REAL_LET_TRANS;
  EXISTS_TAC `-- &M`;
  STRIP_TAC;
  REWRITE_TAC[nmax];
  REWRITE_TAC[REAL_LE_NEG2; REAL_OF_NUM_LE] THEN ARITH_TAC;
  USE_THEN "Z-0" MP_TAC THEN ARITH_TAC;
  STRIP_TAC;
  ASM_MESON_TAC[ARITH_RULE `~(x < &0 /\ &0 < x)`];
  ASM_MESON_TAC[nonconstant;NORMAL_ID];
  (* save xxx *)
  REWRITE_TAC[mono_unbounded_above];
  DISCH_THEN (MP_TAC o ISPEC `&0`);
  STRIP_TAC;
  MP_TAC (ISPEC `-- (X - &1)` REAL_ARCH_SIMPLE);
  DISCH_THEN (X_CHOOSE_TAC `M:num`);
  ABBREV_TAC `k = nmax N M`;
  EXISTS_TAC `-- &k`;
  REPEAT STRIP_TAC;
  REWRITE_TAC [ARITH_RULE `x < y <=> ~(y <= x)`];
  STRIP_TAC;
  MP_TAC (ISPECL [`p:real list`;`y:real`;`-- &k`] POLY_MVT);
  ASM_REWRITE_TAC[];
  STRIP_TAC;
  LABEL_ALL_TAC;
  CLAIM `&0 < (-- &k) - y`;
  USE_THEN "Z-4" MP_TAC THEN REAL_ARITH_TAC;
  STRIP_TAC;
  CLAIM `poly (poly_diff p) x < &0`;
  FIRST_ASSUM MATCH_MP_TAC;
  MATCH_MP_TAC REAL_LTE_TRANS;
  EXISTS_TAC `-- &k`;
  ASM_REWRITE_TAC[];
  MATCH_MP_TAC REAL_LE_TRANS;
  EXISTS_TAC `-- &M`;
  STRIP_TAC;
  USE_THEN "Z-5" (SUBST1_TAC o GSYM);
  REWRITE_TAC[nmax];
  REWRITE_TAC[REAL_LE_NEG2; REAL_OF_NUM_LE] THEN ARITH_TAC;
  USE_THEN "Z-6" MP_TAC THEN REAL_ARITH_TAC;
  STRIP_TAC;
  (* save *)
  CLAIM `N <= k:num`;
  USE_THEN "Z-5" (SUBST1_TAC o GSYM);
  REWRITE_TAC[nmax] THEN ARITH_TAC;
  STRIP_TAC;
  CLAIM `&0 < poly p (-- &k)`;
  ASM_MESON_TAC[];
  STRIP_TAC;
  CLAIM `&0 < poly p (-- &k) - poly p y`;
  LABEL_ALL_TAC;
  USE_ASSUM_LIST ["Z-10";"Z-3"] MP_TAC THEN REAL_ARITH_TAC;
  STRIP_TAC;
  CLAIM `(-- &k - y) * poly (poly_diff p) x < &0`;
  REWRITE_TAC[REAL_MUL_LT];
  ASM_REWRITE_TAC[];
  POP_ASSUM MP_TAC;
  USE_THEN "Z-0" MP_TAC;
  REAL_ARITH_TAC;
]);;
(* }}} *)

let POLY_DIFF_DOWN_LEFT = prove_by_refinement(
 `!p. nonconstant p /\ (?X. !x. x < X ==> &0 < poly (poly_diff p) x) ==>
   (?Y. !y. y < Y ==> poly p y < &0)`,
(* {{{ Proof *)
[
  REPEAT STRIP_TAC;
  CLAIM `mono_unbounded_below (\n. poly p (-- &n))`;
  REWRITE_TAC[POLY_PNEG];
  DISJ_CASES_TAC (ISPEC `degree p` EVEN_OR_ODD);
  MATCH_MP_TAC mua_quotient_limit_neg;
  EXISTS_TAC `&1`;
  EXISTS_TAC `(\n. LAST (pneg p) * &n pow degree (pneg p))`;
  REPEAT STRIP_TAC;
  REAL_ARITH_TAC;
  BETA_TAC;
  MATCH_MP_TAC LIM_POLY2;
  MATCH_EQ_MP_TAC NORMAL_PNEG;
  ASM_MESON_TAC[nonconstant];
  MATCH_MP_TAC POW_UNBB_CON;
  STRIP_TAC;
  REWRITE_TAC[DEGREE_PNEG];
  REWRITE_TAC[degree];
  CLAIM `normalize p = p`;
  ASM_MESON_TAC[nonconstant;normal];
  DISCH_THEN SUBST1_TAC;
  CLAIM `~(LENGTH p = 0)`;
  ASM_MESON_TAC[nonconstant;normal;LENGTH_NZ;LENGTH_0;degree];
  STRIP_TAC;
  CLAIM `~(LENGTH p = 1)`;
  ASM_MESON_TAC[nonconstant;normal;LENGTH_NZ;LENGTH_1;degree];
  POP_ASSUM MP_TAC THEN ARITH_TAC;
  (* save *)
  CLAIM `LAST (pneg p) = LAST p`;
  ASM_MESON_TAC[GSYM POLY_PNEG_LAST;nonconstant;];
  DISCH_THEN SUBST1_TAC;
  ONCE_REWRITE_TAC[REAL_ARITH `x < y <=> ~(x = y) /\ ~(y < x)`];
  STRIP_TAC;
  ASM_MESON_TAC[NORMAL_ID;nonconstant];
  STRIP_TAC;
  CLAIM `ODD (degree (poly_diff p))`;
  ASM_SIMP_TAC[poly_diff_parity2];
  STRIP_TAC;
  CLAIM `nonconstant (poly_diff p)`;
  MATCH_MP_TAC normal_nonconstant;
  STRIP_TAC;
  MATCH_MP_TAC NONCONSTANT_DIFF_NORMAL;
  FIRST_ASSUM MATCH_ACCEPT_TAC;
  POP_ASSUM MP_TAC THEN ARITH_TAC;
  STRIP_TAC;
  CLAIM `mono_unbounded_below (\n. poly (poly_diff p) (-- &n))`;
  MATCH_MP_TAC LAST_UNB_ODD_POS;
  ASM_REWRITE_TAC[];
  ASM_MESON_TAC[POLY_DIFF_LAST_GT];
  REWRITE_TAC[mono_unbounded_below];
  DISCH_THEN (MP_TAC o ISPEC `&0`);
  STRIP_TAC;
  (* save *)
  MP_TAC (ISPEC `-- (X - &1)` REAL_ARCH_SIMPLE);
  DISCH_THEN (X_CHOOSE_TAC `M:num`);
  CLAIM `-- &M <= X - &1`;
  POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
  STRIP_TAC;
  LABEL_ALL_TAC;
  USE_THEN "Z-2" (MP_TAC o ISPEC `nmax M N`);
  STRIP_TAC;
  CLAIM `N <= nmax M N`;
  REWRITE_TAC[nmax_le];
  DISCH_THEN (REWRITE_ASSUMS o list);
  CLAIM `-- &(nmax M N) < X`;
  MATCH_MP_TAC REAL_LET_TRANS;
  EXISTS_TAC `-- &M`;
  STRIP_TAC;
  REWRITE_TAC[nmax];
  REWRITE_TAC[REAL_LE_NEG2; REAL_OF_NUM_LE] THEN ARITH_TAC;
  USE_THEN "Z-0" MP_TAC THEN ARITH_TAC;
  STRIP_TAC;
  ASM_MESON_TAC[ARITH_RULE `~(x < &0 /\ &0 < x)`];
  (* save *)
  REWRITE_TAC[GSYM POLY_PNEG];
  MATCH_MP_TAC LAST_UNB_ODD_POS;
  ASM_REWRITE_TAC[];
  ASM_SIMP_TAC[GSYM POLY_DIFF_LAST_GT];
  CASES_ON `?x. poly_diff p = [x]`;
  POP_ASSUM MP_TAC THEN STRIP_TAC;
  ASM_REWRITE_TAC[LAST];
  LABEL_ALL_TAC;
  USE_THEN "Z-2" MP_TAC;
  POP_ASSUM (fun x -> REWRITE_TAC[x] THEN ASSUME_TAC x);
  REWRITE_TAC[poly];
  REAL_SIMP_TAC;
  REPEAT STRIP_TAC;
  FIRST_ASSUM MATCH_MP_TAC;
  EXISTS_TAC `X - &1`;
  REAL_ARITH_TAC;
  CLAIM `nonconstant (poly_diff p)`;
  REWRITE_TAC[nonconstant];
  STRIP_TAC;
  MATCH_MP_TAC POLY_DIFF_NORMAL;
  FIRST_ASSUM MATCH_ACCEPT_TAC;
  ASM_MESON_TAC[];
  STRIP_TAC;
  CLAIM `EVEN (degree (poly_diff p))`;
  ASM_MESON_TAC[poly_diff_parity];
  STRIP_TAC;
  ONCE_REWRITE_TAC[ARITH_RULE `x < y <=> ~(y < x) /\ ~(y = x)`];
  REPEAT STRIP_TAC;
  CLAIM `mono_unbounded_below (\n. poly (poly_diff p) (-- (&n)))`;
  MATCH_MP_TAC LAST_UNBB_EVEN_NEG;
  ASM_REWRITE_TAC[];
  REWRITE_TAC[mono_unbounded_below];
  DISCH_THEN (MP_TAC o ISPEC `&0`);
  STRIP_TAC;
  (* save *)
  MP_TAC (ISPEC `-- (X - &1)` REAL_ARCH_SIMPLE);
  DISCH_THEN (X_CHOOSE_TAC `M:num`);
  CLAIM `-- &M <= X - &1`;
  POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
  STRIP_TAC;
  LABEL_ALL_TAC;
  USE_THEN "Z-2" (MP_TAC o ISPEC `nmax M N`);
  STRIP_TAC;
  CLAIM `N <= nmax M N`;
  REWRITE_TAC[nmax_le];
  DISCH_THEN (REWRITE_ASSUMS o list);
  CLAIM `-- &(nmax M N) < X`;
  MATCH_MP_TAC REAL_LET_TRANS;
  EXISTS_TAC `-- &M`;
  STRIP_TAC;
  REWRITE_TAC[nmax];
  REWRITE_TAC[REAL_LE_NEG2; REAL_OF_NUM_LE] THEN ARITH_TAC;
  USE_THEN "Z-0" MP_TAC THEN ARITH_TAC;
  STRIP_TAC;
  ASM_MESON_TAC[ARITH_RULE `~(x < &0 /\ &0 < x)`];
  ASM_MESON_TAC[nonconstant;NORMAL_ID];
  (* save *)
  REWRITE_TAC[mono_unbounded_below];
  DISCH_THEN (MP_TAC o ISPEC `&0`);
  STRIP_TAC;
  MP_TAC (ISPEC `-- (X - &1)` REAL_ARCH_SIMPLE);
  DISCH_THEN (X_CHOOSE_TAC `M:num`);
  ABBREV_TAC `k = nmax N M`;
  EXISTS_TAC `-- &k`;
  REPEAT STRIP_TAC;
  REWRITE_TAC [ARITH_RULE `x < y <=> ~(y <= x)`];
  STRIP_TAC;
  MP_TAC (ISPECL [`p:real list`;`y:real`;`-- &k`] POLY_MVT);
  ASM_REWRITE_TAC[];
  STRIP_TAC;
  LABEL_ALL_TAC;
  CLAIM `&0 < (-- &k) - y`;
  USE_THEN "Z-4" MP_TAC THEN REAL_ARITH_TAC;
  STRIP_TAC;
  CLAIM `&0 < poly (poly_diff p) x`;
  FIRST_ASSUM MATCH_MP_TAC;
  MATCH_MP_TAC REAL_LTE_TRANS;
  EXISTS_TAC `-- &k`;
  ASM_REWRITE_TAC[];
  MATCH_MP_TAC REAL_LE_TRANS;
  EXISTS_TAC `-- &M`;
  STRIP_TAC;
  USE_THEN "Z-5" (SUBST1_TAC o GSYM);
  REWRITE_TAC[nmax];
  REWRITE_TAC[REAL_LE_NEG2; REAL_OF_NUM_LE] THEN ARITH_TAC;
  USE_THEN "Z-6" MP_TAC THEN REAL_ARITH_TAC;
  STRIP_TAC;
  (* save *)
  CLAIM `N <= k:num`;
  USE_THEN "Z-5" (SUBST1_TAC o GSYM);
  REWRITE_TAC[nmax] THEN ARITH_TAC;
  STRIP_TAC;
  CLAIM `poly p (-- &k) < &0`;
  ASM_MESON_TAC[];
  STRIP_TAC;
  CLAIM `poly p (-- &k) - poly p y < &0`;
  LABEL_ALL_TAC;
  USE_ASSUM_LIST ["Z-10";"Z-3"] MP_TAC THEN REAL_ARITH_TAC;
  STRIP_TAC;
  CLAIM `&0 < (-- &k - y) * poly (poly_diff p) x`;
  REWRITE_TAC[REAL_MUL_GT];
  ASM_REWRITE_TAC[];
  POP_ASSUM MP_TAC;
  USE_THEN "Z-0" MP_TAC;
  REAL_ARITH_TAC;
]);;
(* }}} *)

let POLY_DIFF_DOWN_LEFT2 = prove_by_refinement(
 `!p X. nonconstant p /\ (!x. x < X ==> &0 < poly (poly_diff p) x) ==>
   (?Y. Y < X /\ (!y. y < Y ==> poly p y < &0))`,
(* {{{ Proof *)
[
  REPEAT STRIP_TAC;
  MP_TAC (ISPEC `p:real list` POLY_DIFF_DOWN_LEFT);
  ASM_REWRITE_TAC[];
  ANTS_TAC;
  ASM_MESON_TAC[];
  STRIP_TAC;
  EXISTS_TAC `min X Y - &1`;
  REPEAT STRIP_TAC;
  REAL_ARITH_TAC;
  FIRST_ASSUM MATCH_MP_TAC;
  POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
]);;
(* }}} *)

let POLY_DIFF_UP_LEFT2 = prove_by_refinement(
 `!p X. nonconstant p /\ (!x. x < X ==> poly (poly_diff p) x < &0) ==>
   (?Y. Y < X /\ (!y. y < Y ==> &0 < poly p y))`,
(* {{{ Proof *)
[
  REPEAT STRIP_TAC;
  MP_TAC (ISPEC `p:real list` POLY_DIFF_UP_LEFT);
  ASM_REWRITE_TAC[];
  ANTS_TAC;
  ASM_MESON_TAC[];
  STRIP_TAC;
  EXISTS_TAC `min X Y - &1`;
  REPEAT STRIP_TAC;
  REAL_ARITH_TAC;
  FIRST_ASSUM MATCH_MP_TAC;
  POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
]);;
(* }}} *)

let POLY_DIFF_DOWN_LEFT3 = prove_by_refinement(
 `!p p' X. nonconstant p ==> (poly_diff p = p') ==>
   (!x. x < X ==> &0 < poly p' x) ==>
     (?Y. Y < X /\ (!y. y < Y ==> poly p y < &0))`,
(* {{{ Proof *)
[
  REPEAT STRIP_TAC;
  MP_TAC (ISPEC `p:real list` POLY_DIFF_DOWN_LEFT);
  ASM_REWRITE_TAC[];
  ANTS_TAC;
  ASM_MESON_TAC[];
  STRIP_TAC;
  EXISTS_TAC `min X Y - &1`;
  REPEAT STRIP_TAC;
  REAL_ARITH_TAC;
  FIRST_ASSUM MATCH_MP_TAC;
  POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
]);;
(* }}} *)

let POLY_DIFF_UP_LEFT3 = prove_by_refinement(
 `!p p' X. nonconstant p ==> (poly_diff p = p') ==>
   (!x. x < X ==> poly p' x < &0) ==>
     (?Y. Y < X /\ (!y. y < Y ==> &0 < poly p y))`,
(* {{{ Proof *)
[
  REPEAT STRIP_TAC;
  MP_TAC (ISPEC `p:real list` POLY_DIFF_UP_LEFT);
  ASM_REWRITE_TAC[];
  ANTS_TAC;
  ASM_MESON_TAC[];
  STRIP_TAC;
  EXISTS_TAC `min X Y - &1`;
  REPEAT STRIP_TAC;
  REAL_ARITH_TAC;
  FIRST_ASSUM MATCH_MP_TAC;
  POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
]);;
(* }}} *)

let POLY_DIFF_DOWN_LEFT4 = prove_by_refinement(
 `!p p' X. nonconstant p ==> (poly_diff p = p') ==>
   (!x. x < X ==> &0 < poly p' x) ==>
     (?Y. Y < X /\ (!y. y <= Y ==> poly p y < &0))`,
(* {{{ Proof *)
[
  REPEAT STRIP_TAC;
  MP_TAC (ISPECL[ `p:real list`;`p':real list`;`X:real`] POLY_DIFF_DOWN_LEFT3);
  ASM_REWRITE_TAC[];
  REPEAT STRIP_TAC;
  EXISTS_TAC `Y - &1`;
  STRIP_TAC;
  POP_ASSUM IGNORE;
  POP_ASSUM MP_TAC;
  REAL_ARITH_TAC;
  REPEAT STRIP_TAC;
  FIRST_ASSUM MATCH_MP_TAC;
  POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
]);;
(* }}} *)

let POLY_DIFF_UP_LEFT4 = prove_by_refinement(
 `!p p' X. nonconstant p ==> (poly_diff p = p') ==>
   (!x. x < X ==> poly p' x < &0) ==>
     (?Y. Y < X /\ (!y. y <= Y ==> &0 < poly p y))`,
(* {{{ Proof *)
[
  REPEAT STRIP_TAC;
  MP_TAC (ISPECL[ `p:real list`;`p':real list`;`X:real`] POLY_DIFF_UP_LEFT3);
  ASM_REWRITE_TAC[];
  REPEAT STRIP_TAC;
  EXISTS_TAC `Y - &1`;
  STRIP_TAC;
  POP_ASSUM IGNORE;
  POP_ASSUM MP_TAC;
  REAL_ARITH_TAC;
  REPEAT STRIP_TAC;
  FIRST_ASSUM MATCH_MP_TAC;
  POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
]);;
(* }}} *)

let POLY_DIFF_DOWN_LEFT5 = prove_by_refinement(
 `!p p' X. nonconstant p ==> (poly_diff p = p') ==>
   (!x. x < X ==> poly p' x > &0) ==>
     (?Y. Y < X /\ (!y. y <= Y ==> poly p y < &0))`,
(* {{{ Proof *)
[
  REWRITE_TAC[real_gt];
  ASM_MESON_TAC[POLY_DIFF_DOWN_LEFT4];
]);;
(* }}} *)

let POLY_DIFF_UP_LEFT5 = prove_by_refinement(
 `!p p' X. nonconstant p ==> (poly_diff p = p') ==>
   (!x. x < X ==> poly p' x < &0) ==>
     (?Y. Y < X /\ (!y. y <= Y ==> poly p y > &0))`,
(* {{{ Proof *)
[
  REWRITE_TAC[real_gt];
  MESON_TAC[POLY_DIFF_UP_LEFT4];
]);;
(* }}} *)

let NORMAL_PDIFF_LEM = prove_by_refinement(
 `!p. normal (poly_diff p) ==> nonconstant p`,
(* {{{ Proof *)
[
  LIST_INDUCT_TAC;
  REWRITE_TAC[normal;poly_diff;poly_diff_aux];
  REWRITE_TAC[nonconstant];
  REWRITE_TAC[poly_diff;poly_diff_aux;NOT_CONS_NIL;TL;];
  REPEAT STRIP_TAC;
  MATCH_MP_TAC NORMAL_CONS;
  ASM_MESON_TAC[POLY_DIFF_AUX_NORMAL;ARITH_RULE `~(1 = 0)`];
  CLAIM `t = []`;
  ASM_MESON_TAC !LIST_REWRITES;
  DISCH_THEN (REWRITE_ASSUMS o list);
  ASM_MESON_TAC[normal;poly_diff_aux];
]);;
(* }}} *)

let NORMAL_PDIFF = prove_by_refinement(
 `!p. nonconstant p = normal (poly_diff p)`,
(* {{{ Proof *)
[
  MESON_TAC[NORMAL_PDIFF_LEM;POLY_DIFF_NORMAL];
]);;
(* }}} *)

let POLY_DIFF_UP_RIGHT2 = prove_by_refinement(
 `!p p' X. nonconstant p ==> (poly_diff p = p') ==>
     (!x. X < x ==> &0 < poly p' x) ==>
     (?Y. X < Y /\ (!y. Y <= y ==> &0 < poly p y))`,
(* {{{ Proof *)
[
  REPEAT STRIP_TAC;
  MP_TAC (ISPECL[ `p:real list`] (GEN_ALL POLY_DIFF_UP_RIGHT));
  ASM_REWRITE_TAC[];
  ANTS_TAC;
  ASM_MESON_TAC[];
  REPEAT STRIP_TAC;
  EXISTS_TAC `(max X Y) + &1`;
  STRIP_TAC;
  REAL_ARITH_TAC;
  REPEAT STRIP_TAC;
  FIRST_ASSUM MATCH_MP_TAC;
  POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
]);;
(* }}} *)

let POLY_DIFF_DOWN_RIGHT2 = prove_by_refinement(
 `!p p' X. nonconstant p ==> (poly_diff p = p') ==>
     (!x. X < x ==> poly p' x < &0) ==>
     (?Y. X < Y /\ (!y. Y <= y ==> poly p y < &0))`,
(* {{{ Proof *)
[
  REPEAT STRIP_TAC;
  MP_TAC (ISPECL[ `p:real list`] (GEN_ALL POLY_DIFF_DOWN_RIGHT));
  ASM_REWRITE_TAC[];
  ANTS_TAC;
  ASM_MESON_TAC[];
  REPEAT STRIP_TAC;
  EXISTS_TAC `(max X Y) + &1`;
  STRIP_TAC;
  REAL_ARITH_TAC;
  REPEAT STRIP_TAC;
  FIRST_ASSUM MATCH_MP_TAC;
  POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
]);;
(* }}} *)

let POLY_DIFF_UP_RIGHT3 = prove_by_refinement(
 `!p p' X. nonconstant p ==> (poly_diff p = p') ==>
     (!x. X < x ==> poly p' x > &0) ==>
     (?Y. X < Y /\ (!y. Y <= y ==> poly p y > &0))`,
(* {{{ Proof *)
[
  REWRITE_TAC[real_gt;real_ge];
  MESON_TAC[POLY_DIFF_UP_RIGHT2];
]);;
(* }}} *)

let POLY_DIFF_DOWN_RIGHT3 = prove_by_refinement(
 `!p p' X. nonconstant p ==> (poly_diff p = p') ==>
     (!x. X < x ==> poly p' x < &0) ==>
     (?Y. X < Y /\ (!y. Y <= y ==> poly p y < &0))`,
(* {{{ Proof *)
[
  REWRITE_TAC[real_gt;real_ge];
  MESON_TAC[POLY_DIFF_DOWN_RIGHT2];
]);;
(* }}} *)




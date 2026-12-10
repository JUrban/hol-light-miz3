let [pth_0g;pth_0l;pth_gg;pth_gl;pth_lg;pth_ll] =
   [(Miz3_inline.theorem "@binding:Rqe/signs_thms.ml:1:5:pth_0g:0" {miz|parameter c p be real;
(p:real) = (real_of_num:num->real)0
==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
==> (real_mul:real->real->real) (c:real) (p:real) =
    (real_of_num:num->real)0 [1]
proof
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) (p:real) (c:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (c:real) (p:real)) [2]
    by REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (c:real) (p:real)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_MUL))),2;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) (p:real)
  ((real_neg:real->real) (c:real)))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (c:real) (p:real))) [4]
    from REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (c:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (c:real) (p:real))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_MUL))),4;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) ((real_neg:real->real) (p:real))
  (c:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (c:real) (p:real))) [6]
    from REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (p:real)) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (c:real) (p:real))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_MUL))),6;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) ((real_neg:real->real) (p:real))
  ((real_neg:real->real) (c:real)))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (c:real) (p:real)) [8]
    from REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (p:real)) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (c:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (c:real) (p:real)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_MUL))),8;
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
   (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (c:real) (p:real))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
   (real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (c:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real)
       ((real_mul:real->real->real) (c:real) (p:real)))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (p:real)) /\
   (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real)
       ((real_mul:real->real->real) (c:real) (p:real)))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (p:real)) /\
   (real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (c:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (c:real) (p:real))) [10]
    by MIZ3_HOL_BRANCHES [] 4 (REPEAT CONJ_TAC),3,5,7,9;
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (c:real) (p:real))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real) (c:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real)
       ((real_mul:real->real->real) (c:real) (p:real)))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (p:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real)
       ((real_mul:real->real->real) (c:real) (p:real)))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (p:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real) (c:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (c:real) (p:real))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_IMP]),10;
  ((real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) [12] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "(x > &0 <=> &0 < x) /\\ (x < &0 <=> &0 < --x)");
  REAL_ARITH (parse_term "~(p = &0) <=> p < &0 \\/ p > &0")]),11;
  ((p:real) = (real_of_num:num->real)0
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_mul:real->real->real) (c:real) (p:real) =
       (real_of_num:num->real)0) /\
  ((p:real) = (real_of_num:num->real)0
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_mul:real->real->real) (c:real) (p:real) =
       (real_of_num:num->real)0) /\
  ((real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) [13]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REAL_MUL_RZERO]),12;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "((p = &0) ==> c > &0 ==> (c * p = &0)) /\\\n     ((p = &0) ==> c < &0 ==> (c * p = &0)) /\\\n     (p > &0 ==> c > &0 ==> c * p > &0) /\\\n     (p > &0 ==> c < &0 ==> c * p < &0) /\\\n     (p < &0 ==> c > &0 ==> c * p < &0) /\\\n     (p < &0 ==> c < &0 ==> c * p > &0)") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 0))),13;
|miz});(Miz3_inline.theorem "@binding:Rqe/signs_thms.ml:1:12:pth_0l:0" {miz|parameter c p be real;
(p:real) = (real_of_num:num->real)0
==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
==> (real_mul:real->real->real) (c:real) (p:real) =
    (real_of_num:num->real)0 [1]
proof
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) (p:real) (c:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (c:real) (p:real)) [2]
    by REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (c:real) (p:real)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_MUL))),2;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) (p:real)
  ((real_neg:real->real) (c:real)))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (c:real) (p:real))) [4]
    from REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (c:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (c:real) (p:real))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_MUL))),4;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) ((real_neg:real->real) (p:real))
  (c:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (c:real) (p:real))) [6]
    from REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (p:real)) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (c:real) (p:real))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_MUL))),6;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) ((real_neg:real->real) (p:real))
  ((real_neg:real->real) (c:real)))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (c:real) (p:real)) [8]
    from REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (p:real)) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (c:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (c:real) (p:real)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_MUL))),8;
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
   (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (c:real) (p:real))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
   (real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (c:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real)
       ((real_mul:real->real->real) (c:real) (p:real)))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (p:real)) /\
   (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real)
       ((real_mul:real->real->real) (c:real) (p:real)))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (p:real)) /\
   (real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (c:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (c:real) (p:real))) [10]
    by MIZ3_HOL_BRANCHES [] 4 (REPEAT CONJ_TAC),3,5,7,9;
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (c:real) (p:real))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real) (c:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real)
       ((real_mul:real->real->real) (c:real) (p:real)))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (p:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real)
       ((real_mul:real->real->real) (c:real) (p:real)))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (p:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real) (c:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (c:real) (p:real))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_IMP]),10;
  ((real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) [12] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "(x > &0 <=> &0 < x) /\\ (x < &0 <=> &0 < --x)");
  REAL_ARITH (parse_term "~(p = &0) <=> p < &0 \\/ p > &0")]),11;
  ((p:real) = (real_of_num:num->real)0
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_mul:real->real->real) (c:real) (p:real) =
       (real_of_num:num->real)0) /\
  ((p:real) = (real_of_num:num->real)0
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_mul:real->real->real) (c:real) (p:real) =
       (real_of_num:num->real)0) /\
  ((real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) [13]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REAL_MUL_RZERO]),12;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "((p = &0) ==> c > &0 ==> (c * p = &0)) /\\\n     ((p = &0) ==> c < &0 ==> (c * p = &0)) /\\\n     (p > &0 ==> c > &0 ==> c * p > &0) /\\\n     (p > &0 ==> c < &0 ==> c * p < &0) /\\\n     (p < &0 ==> c > &0 ==> c * p < &0) /\\\n     (p < &0 ==> c < &0 ==> c * p > &0)") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 1))),13;
|miz});(Miz3_inline.theorem "@binding:Rqe/signs_thms.ml:1:19:pth_gg:0" {miz|parameter c p be real;
(real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
==> (real_gt:real->real->bool)
    ((real_mul:real->real->real) (c:real) (p:real))
    ((real_of_num:num->real)0) [1]
proof
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) (p:real) (c:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (c:real) (p:real)) [2]
    by REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (c:real) (p:real)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_MUL))),2;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) (p:real)
  ((real_neg:real->real) (c:real)))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (c:real) (p:real))) [4]
    from REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (c:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (c:real) (p:real))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_MUL))),4;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) ((real_neg:real->real) (p:real))
  (c:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (c:real) (p:real))) [6]
    from REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (p:real)) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (c:real) (p:real))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_MUL))),6;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) ((real_neg:real->real) (p:real))
  ((real_neg:real->real) (c:real)))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (c:real) (p:real)) [8]
    from REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (p:real)) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (c:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (c:real) (p:real)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_MUL))),8;
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
   (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (c:real) (p:real))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
   (real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (c:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real)
       ((real_mul:real->real->real) (c:real) (p:real)))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (p:real)) /\
   (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real)
       ((real_mul:real->real->real) (c:real) (p:real)))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (p:real)) /\
   (real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (c:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (c:real) (p:real))) [10]
    by MIZ3_HOL_BRANCHES [] 4 (REPEAT CONJ_TAC),3,5,7,9;
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (c:real) (p:real))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real) (c:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real)
       ((real_mul:real->real->real) (c:real) (p:real)))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (p:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real)
       ((real_mul:real->real->real) (c:real) (p:real)))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (p:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real) (c:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (c:real) (p:real))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_IMP]),10;
  ((real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) [12] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "(x > &0 <=> &0 < x) /\\ (x < &0 <=> &0 < --x)");
  REAL_ARITH (parse_term "~(p = &0) <=> p < &0 \\/ p > &0")]),11;
  ((p:real) = (real_of_num:num->real)0
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_mul:real->real->real) (c:real) (p:real) =
       (real_of_num:num->real)0) /\
  ((p:real) = (real_of_num:num->real)0
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_mul:real->real->real) (c:real) (p:real) =
       (real_of_num:num->real)0) /\
  ((real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) [13]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REAL_MUL_RZERO]),12;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "((p = &0) ==> c > &0 ==> (c * p = &0)) /\\\n     ((p = &0) ==> c < &0 ==> (c * p = &0)) /\\\n     (p > &0 ==> c > &0 ==> c * p > &0) /\\\n     (p > &0 ==> c < &0 ==> c * p < &0) /\\\n     (p < &0 ==> c > &0 ==> c * p < &0) /\\\n     (p < &0 ==> c < &0 ==> c * p > &0)") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 2))),13;
|miz});(Miz3_inline.theorem "@binding:Rqe/signs_thms.ml:1:26:pth_gl:0" {miz|parameter c p be real;
(real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
==> (real_lt:real->real->bool)
    ((real_mul:real->real->real) (c:real) (p:real))
    ((real_of_num:num->real)0) [1]
proof
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) (p:real) (c:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (c:real) (p:real)) [2]
    by REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (c:real) (p:real)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_MUL))),2;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) (p:real)
  ((real_neg:real->real) (c:real)))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (c:real) (p:real))) [4]
    from REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (c:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (c:real) (p:real))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_MUL))),4;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) ((real_neg:real->real) (p:real))
  (c:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (c:real) (p:real))) [6]
    from REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (p:real)) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (c:real) (p:real))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_MUL))),6;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) ((real_neg:real->real) (p:real))
  ((real_neg:real->real) (c:real)))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (c:real) (p:real)) [8]
    from REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (p:real)) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (c:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (c:real) (p:real)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_MUL))),8;
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
   (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (c:real) (p:real))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
   (real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (c:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real)
       ((real_mul:real->real->real) (c:real) (p:real)))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (p:real)) /\
   (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real)
       ((real_mul:real->real->real) (c:real) (p:real)))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (p:real)) /\
   (real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (c:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (c:real) (p:real))) [10]
    by MIZ3_HOL_BRANCHES [] 4 (REPEAT CONJ_TAC),3,5,7,9;
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (c:real) (p:real))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real) (c:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real)
       ((real_mul:real->real->real) (c:real) (p:real)))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (p:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real)
       ((real_mul:real->real->real) (c:real) (p:real)))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (p:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real) (c:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (c:real) (p:real))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_IMP]),10;
  ((real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) [12] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "(x > &0 <=> &0 < x) /\\ (x < &0 <=> &0 < --x)");
  REAL_ARITH (parse_term "~(p = &0) <=> p < &0 \\/ p > &0")]),11;
  ((p:real) = (real_of_num:num->real)0
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_mul:real->real->real) (c:real) (p:real) =
       (real_of_num:num->real)0) /\
  ((p:real) = (real_of_num:num->real)0
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_mul:real->real->real) (c:real) (p:real) =
       (real_of_num:num->real)0) /\
  ((real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) [13]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REAL_MUL_RZERO]),12;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "((p = &0) ==> c > &0 ==> (c * p = &0)) /\\\n     ((p = &0) ==> c < &0 ==> (c * p = &0)) /\\\n     (p > &0 ==> c > &0 ==> c * p > &0) /\\\n     (p > &0 ==> c < &0 ==> c * p < &0) /\\\n     (p < &0 ==> c > &0 ==> c * p < &0) /\\\n     (p < &0 ==> c < &0 ==> c * p > &0)") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 3))),13;
|miz});(Miz3_inline.theorem "@binding:Rqe/signs_thms.ml:1:33:pth_lg:0" {miz|parameter c p be real;
(real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
==> (real_lt:real->real->bool)
    ((real_mul:real->real->real) (c:real) (p:real))
    ((real_of_num:num->real)0) [1]
proof
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) (p:real) (c:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (c:real) (p:real)) [2]
    by REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (c:real) (p:real)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_MUL))),2;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) (p:real)
  ((real_neg:real->real) (c:real)))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (c:real) (p:real))) [4]
    from REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (c:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (c:real) (p:real))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_MUL))),4;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) ((real_neg:real->real) (p:real))
  (c:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (c:real) (p:real))) [6]
    from REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (p:real)) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (c:real) (p:real))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_MUL))),6;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) ((real_neg:real->real) (p:real))
  ((real_neg:real->real) (c:real)))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (c:real) (p:real)) [8]
    from REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (p:real)) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (c:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (c:real) (p:real)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_MUL))),8;
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
   (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (c:real) (p:real))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
   (real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (c:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real)
       ((real_mul:real->real->real) (c:real) (p:real)))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (p:real)) /\
   (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real)
       ((real_mul:real->real->real) (c:real) (p:real)))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (p:real)) /\
   (real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (c:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (c:real) (p:real))) [10]
    by MIZ3_HOL_BRANCHES [] 4 (REPEAT CONJ_TAC),3,5,7,9;
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (c:real) (p:real))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real) (c:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real)
       ((real_mul:real->real->real) (c:real) (p:real)))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (p:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real)
       ((real_mul:real->real->real) (c:real) (p:real)))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (p:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real) (c:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (c:real) (p:real))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_IMP]),10;
  ((real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) [12] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "(x > &0 <=> &0 < x) /\\ (x < &0 <=> &0 < --x)");
  REAL_ARITH (parse_term "~(p = &0) <=> p < &0 \\/ p > &0")]),11;
  ((p:real) = (real_of_num:num->real)0
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_mul:real->real->real) (c:real) (p:real) =
       (real_of_num:num->real)0) /\
  ((p:real) = (real_of_num:num->real)0
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_mul:real->real->real) (c:real) (p:real) =
       (real_of_num:num->real)0) /\
  ((real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) [13]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REAL_MUL_RZERO]),12;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "((p = &0) ==> c > &0 ==> (c * p = &0)) /\\\n     ((p = &0) ==> c < &0 ==> (c * p = &0)) /\\\n     (p > &0 ==> c > &0 ==> c * p > &0) /\\\n     (p > &0 ==> c < &0 ==> c * p < &0) /\\\n     (p < &0 ==> c > &0 ==> c * p < &0) /\\\n     (p < &0 ==> c < &0 ==> c * p > &0)") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 4))),13;
|miz});(Miz3_inline.theorem "@binding:Rqe/signs_thms.ml:1:40:pth_ll:0" {miz|parameter c p be real;
(real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
==> (real_gt:real->real->bool)
    ((real_mul:real->real->real) (c:real) (p:real))
    ((real_of_num:num->real)0) [1]
proof
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) (p:real) (c:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (c:real) (p:real)) [2]
    by REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (c:real) (p:real)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_MUL))),2;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) (p:real)
  ((real_neg:real->real) (c:real)))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (c:real) (p:real))) [4]
    from REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (c:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (c:real) (p:real))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_MUL))),4;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) ((real_neg:real->real) (p:real))
  (c:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (c:real) (p:real))) [6]
    from REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (p:real)) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_neg:real->real)
      ((real_mul:real->real->real) (c:real) (p:real))) [7]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_MUL))),6;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_mul:real->real->real) ((real_neg:real->real) (p:real))
  ((real_neg:real->real) (c:real)))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (c:real) (p:real)) [8]
    from REAL_ARITH_TAC;
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (p:real)) /\
  (real_lt:real->real->bool) ((real_of_num:num->real)0)
  ((real_neg:real->real) (c:real))
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_mul:real->real->real) (c:real) (p:real)) [9]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP REAL_LT_MUL))),8;
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
   (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (c:real) (p:real))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real) /\
   (real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (c:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real)
       ((real_mul:real->real->real) (c:real) (p:real)))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (p:real)) /\
   (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real)
       ((real_mul:real->real->real) (c:real) (p:real)))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (p:real)) /\
   (real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (c:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (c:real) (p:real))) [10]
    by MIZ3_HOL_BRANCHES [] 4 (REPEAT CONJ_TAC),3,5,7,9;
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (c:real) (p:real))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0) (p:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real) (c:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real)
       ((real_mul:real->real->real) (c:real) (p:real)))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (p:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real)
       ((real_mul:real->real->real) (c:real) (p:real)))) /\
  ((real_lt:real->real->bool) ((real_of_num:num->real)0)
   ((real_neg:real->real) (p:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_neg:real->real) (c:real))
   ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
       ((real_mul:real->real->real) (c:real) (p:real))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_IMP]),10;
  ((real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) [12] by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "(x > &0 <=> &0 < x) /\\ (x < &0 <=> &0 < --x)");
  REAL_ARITH (parse_term "~(p = &0) <=> p < &0 \\/ p > &0")]),11;
  ((p:real) = (real_of_num:num->real)0
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_mul:real->real->real) (c:real) (p:real) =
       (real_of_num:num->real)0) /\
  ((p:real) = (real_of_num:num->real)0
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_mul:real->real->real) (c:real) (p:real) =
       (real_of_num:num->real)0) /\
  ((real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_gt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) /\
  ((real_lt:real->real->bool) (p:real) ((real_of_num:num->real)0)
   ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
   ==> (real_gt:real->real->bool)
       ((real_mul:real->real->real) (c:real) (p:real))
       ((real_of_num:num->real)0)) [13]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [REAL_MUL_RZERO]),12;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN (parse_term
  "((p = &0) ==> c > &0 ==> (c * p = &0)) /\\\n     ((p = &0) ==> c < &0 ==> (c * p = &0)) /\\\n     (p > &0 ==> c > &0 ==> c * p > &0) /\\\n     (p > &0 ==> c < &0 ==> c * p < &0) /\\\n     (p < &0 ==> c > &0 ==> c * p < &0) /\\\n     (p < &0 ==> c < &0 ==> c * p > &0)") (fun th -> ACCEPT_TAC (List.nth (CONJUNCTS th) 5))),13;
|miz})];;

let pth_nzg = prove_by_refinement(
  `p <> &0 ==> c > &0 ==> c * p <> &0`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/signs_thms.ml:16:4:pth_nzg:0", {miz|parameter c p be real;
p <> &0 ==> c > &0 ==> c * p <> &0 by (REWRITE_TAC [NEQ; REAL_ENTIRE] THEN REAL_ARITH_TAC);
|miz}))]);;
(* }}} *)

let pth_nzl = prove_by_refinement(
  `p <> &0 ==> c < &0 ==> c * p <> &0`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/signs_thms.ml:24:4:pth_nzl:0", {miz|parameter c p be real;
p <> &0 ==> c < &0 ==> c * p <> &0 by (REWRITE_TAC [NEQ; REAL_ENTIRE] THEN REAL_ARITH_TAC);
|miz}))]);;
(* }}} *)

let signs_lem01 = prove_by_refinement(
  `c < &0 ==> p < &0 ==> (c * p = p') ==> p' > &0`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/signs_thms.ml:32:4:signs_lem01:0", {miz|parameter c p p' be real;
c < &0 ==> p < &0 ==> c * p = p' ==> p' > &0 by ASM_MESON_TAC [REAL_MUL_LT; REAL_MUL_GT; real_gt];
|miz}))]);;
(* }}} *)

let signs_lem02 = prove_by_refinement(
  `c > &0 ==> p < &0 ==> (c * p = p') ==> p' < &0`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/signs_thms.ml:40:4:signs_lem02:0", {miz|parameter c p p' be real;
c > &0 ==> p < &0 ==> c * p = p' ==> p' < &0 by ASM_MESON_TAC [REAL_MUL_LT; REAL_MUL_GT; real_gt];
|miz}))]);;
(* }}} *)

let signs_lem03 = prove_by_refinement(
  `c < &0 ==> p > &0 ==> (c * p = p') ==> p' < &0`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/signs_thms.ml:48:4:signs_lem03:0", {miz|parameter c p p' be real;
c < &0 ==> p > &0 ==> c * p = p' ==> p' < &0 by ASM_MESON_TAC [REAL_MUL_LT; REAL_MUL_GT; real_gt];
|miz}))]);;
(* }}} *)

let signs_lem04 = prove_by_refinement(
  `c > &0 ==> p > &0 ==> (c * p = p') ==> p' > &0`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/signs_thms.ml:56:4:signs_lem04:0", {miz|parameter c p p' be real;
c > &0 ==> p > &0 ==> c * p = p' ==> p' > &0 by ASM_MESON_TAC [REAL_MUL_LT; REAL_MUL_GT; real_gt];
|miz}))]);;
(* }}} *)

let signs_lem05 = prove_by_refinement(
  `c < &0 ==> (p = &0) ==> (c * p = p') ==> (p' = &0)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/signs_thms.ml:64:4:signs_lem05:0", {miz|parameter c p p' be real;
c < &0 ==> p = &0 ==> c * p = p' ==> p' = &0 by ASM_MESON_TAC [REAL_MUL_LT; REAL_MUL_GT; real_gt; REAL_MUL_RZERO];
|miz}))]);;
(* }}} *)

let signs_lem06 = prove_by_refinement(
  `c > &0 ==> (p = &0) ==> (c * p = p') ==> (p' = &0)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/signs_thms.ml:72:4:signs_lem06:0", {miz|parameter c p p' be real;
c > &0 ==> p = &0 ==> c * p = p' ==> p' = &0 by ASM_MESON_TAC [REAL_MUL_LT; REAL_MUL_GT; real_gt; REAL_MUL_RZERO];
|miz}))]);;
(* }}} *)

let signs_lem07 = prove_by_refinement(
  `c < &0 ==> p <> &0 ==> (c * p = p') ==> p' <> &0`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/signs_thms.ml:80:4:signs_lem07:0", {miz|parameter c p p' be real;
c < &0 ==> p <> &0 ==> c * p = p' ==> p' <> &0 by ASM_MESON_TAC
  [NEQ;
  REAL_MUL_LT;
  REAL_MUL_GT;
  real_gt;
  REAL_MUL_RZERO;
  REAL_ENTIRE;
  REAL_GT_IMP_NZ];
|miz}))]);;

(* }}} *)

let signs_lem08 = prove_by_refinement(
  `c > &0 ==> p <> &0 ==> (c * p = p') ==> p' <> &0`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/signs_thms.ml:90:4:signs_lem08:0", {miz|parameter c p p' be real;
c > &0 ==> p <> &0 ==> c * p = p' ==> p' <> &0 by ASM_MESON_TAC
  [NEQ;
  REAL_MUL_LT;
  REAL_MUL_GT;
  real_gt;
  REAL_MUL_RZERO;
  REAL_ENTIRE;
  REAL_LT_IMP_NZ];
|miz}))]);;

(* }}} *)

let signs_lem002 = prove_by_refinement(
  `!p. (p = &0) \/ (p <> &0)`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/signs_thms.ml:100:4:signs_lem002:0", {miz|forall p. p = &0 \/ p <> &0 by MESON_TAC [NEQ];
|miz}))]);;
(* }}} *)

let signs_lem003 = (Miz3_inline.theorem "@binding:Rqe/signs_thms.ml:108:4:signs_lem003:0" {miz|parameter a x b y be bool;
(a:bool) \/ (b:bool)
==> ((a:bool) ==> (x:bool))
==> ((b:bool) ==> (y:bool))
==> (a:bool) /\ (x:bool) \/ (b:bool) /\ (y:bool) [1] by ACCEPT_TAC (TAUT
  (parse_term "a \\/ b ==> (a ==> x) ==> (b ==> y) ==> (a /\\ x \\/ b /\\ y)"));
|miz});;

let sz_z_thm = ref TRUTH;;
let sz_nz_thm = ref TRUTH;;

let PULL_CASES_THM = Miz3_inline.prove
 (`!a p p0 p1.
((a = &0) /\ (p <=> p0) \/ (a <> &0) /\ (p <=> p1)) <=> ((p <=> (a = &0) /\ p0 \/ a <> &0 /\ p1 ))`,
(* {{{ Proof *)
   ("@binding:Rqe/signs_thms.ml:113:4:PULL_CASES_THM:0", {miz|!(a:real) (p:bool) (p0:bool) (p1:bool).
    ((a:real) = (real_of_num:num->real)0 /\ (p:bool) = (p0:bool) \/
     (a:real) <> (real_of_num:num->real)0 /\ (p:bool) = (p1:bool)) =
    (p:bool) =
    ((a:real) = (real_of_num:num->real)0 /\ (p0:bool) \/
     (a:real) <> (real_of_num:num->real)0 /\ (p1:bool)) [1]
proof
  !(p:bool) (p0:bool) (p1:bool) (a:real).
      ((a:real) = (real_of_num:num->real)0 /\ (p:bool) = (p0:bool) \/
       (a:real) <> (real_of_num:num->real)0 /\ (p:bool) = (p1:bool)) =
      (p:bool) =
      ((a:real) = (real_of_num:num->real)0 /\ (p0:bool) \/
       (a:real) <> (real_of_num:num->real)0 /\ (p1:bool)) [2]
  proof
    let p p0 p1 be bool;
    let a be real;
    ((a:real) = (real_of_num:num->real)0 /\ (T:bool) = (T:bool) \/
     ~((a:real) = (real_of_num:num->real)0) /\ (T:bool) = (T:bool)) =
    (T:bool) =
    ((a:real) = (real_of_num:num->real)0 /\ (T:bool) \/
     ~((a:real) = (real_of_num:num->real)0) /\ (T:bool)) [3]
      by ASM_REWRITE_TAC [];
    ((a:real) = (real_of_num:num->real)0 /\ (T:bool) = (T:bool) \/
     ~((a:real) = (real_of_num:num->real)0) /\ (T:bool) = (F:bool)) =
    (T:bool) =
    ((a:real) = (real_of_num:num->real)0 /\ (T:bool) \/
     ~((a:real) = (real_of_num:num->real)0) /\ (F:bool)) [4]
      from ASM_REWRITE_TAC [];
    ((a:real) = (real_of_num:num->real)0 /\ (T:bool) = (F:bool) \/
     ~((a:real) = (real_of_num:num->real)0) /\ (T:bool) = (T:bool)) =
    (T:bool) =
    ((a:real) = (real_of_num:num->real)0 /\ (F:bool) \/
     ~((a:real) = (real_of_num:num->real)0) /\ (T:bool)) [5]
      from ASM_REWRITE_TAC [];
    ((a:real) = (real_of_num:num->real)0 /\ (T:bool) = (F:bool) \/
     ~((a:real) = (real_of_num:num->real)0) /\ (T:bool) = (F:bool)) =
    (T:bool) =
    ((a:real) = (real_of_num:num->real)0 /\ (F:bool) \/
     ~((a:real) = (real_of_num:num->real)0) /\ (F:bool)) [6]
      from ASM_REWRITE_TAC [];
    (a:real) = (real_of_num:num->real)0 \/
    ~((a:real) = (real_of_num:num->real)0) [7] from REAL_ARITH_TAC;
    ((a:real) = (real_of_num:num->real)0 /\ (F:bool) = (T:bool) \/
     ~((a:real) = (real_of_num:num->real)0) /\ (F:bool) = (T:bool)) =
    (F:bool) =
    ((a:real) = (real_of_num:num->real)0 /\ (T:bool) \/
     ~((a:real) = (real_of_num:num->real)0) /\ (T:bool)) [8]
      by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC []),7;
    ((a:real) = (real_of_num:num->real)0 /\ (F:bool) = (T:bool) \/
     ~((a:real) = (real_of_num:num->real)0) /\ (F:bool) = (F:bool)) =
    (F:bool) =
    ((a:real) = (real_of_num:num->real)0 /\ (T:bool) \/
     ~((a:real) = (real_of_num:num->real)0) /\ (F:bool)) [9]
      from ASM_REWRITE_TAC [];
    ((a:real) = (real_of_num:num->real)0 /\ (F:bool) = (F:bool) \/
     ~((a:real) = (real_of_num:num->real)0) /\ (F:bool) = (T:bool)) =
    (F:bool) =
    ((a:real) = (real_of_num:num->real)0 /\ (F:bool) \/
     ~((a:real) = (real_of_num:num->real)0) /\ (T:bool)) [10]
      from ASM_REWRITE_TAC [];
    ((a:real) = (real_of_num:num->real)0 /\ (F:bool) = (F:bool) \/
     ~((a:real) = (real_of_num:num->real)0) /\ (F:bool) = (F:bool)) =
    (F:bool) =
    ((a:real) = (real_of_num:num->real)0 /\ (F:bool) \/
     ~((a:real) = (real_of_num:num->real)0) /\ (F:bool)) [11]
      by MIZ3_HOL_BRANCHES [] 1 (ASM_REWRITE_TAC []),7;
    ((a:real) = (real_of_num:num->real)0 /\ (p:bool) = (p0:bool) \/
     ~((a:real) = (real_of_num:num->real)0) /\ (p:bool) = (p1:bool)) =
    (p:bool) =
    ((a:real) = (real_of_num:num->real)0 /\ (p0:bool) \/
     ~((a:real) = (real_of_num:num->real)0) /\ (p1:bool)) [12] by MIZ3_HOL_BRANCHES [] 16 (MAP_EVERY BOOL_CASES_TAC
  [parse_term "p:bool";
  parse_term "p0:bool";
  parse_term "p1:bool";
  parse_term "p2:bool"]),3,3,4,4,5,5,6,6,8,8,9,9,10,10,11,11;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NEQ]),12;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;
(* }}} *)

let signs_lem0002 = Miz3_inline.prove(
  `!p. p <> &0 ==> (p > &0) \/ (p < &0)`,("@binding:Rqe/signs_thms.ml:121:4:signs_lem0002:0", {miz|forall p. p <> &0 ==> p > &0 \/ p < &0 by (REWRITE_TAC [NEQ] THEN REAL_ARITH_TAC);
|miz}));;
let signs_lem0003 = (Miz3_inline.theorem "@binding:Rqe/signs_thms.ml:123:4:signs_lem0003:0" {miz|parameter a x b y be bool;
(a:bool) \/ (b:bool)
==> ((a:bool) ==> (x:bool))
==> ((b:bool) ==> (y:bool))
==> (a:bool) /\ (x:bool) \/ (b:bool) /\ (y:bool) [1] by ACCEPT_TAC (TAUT
  (parse_term "a \\/ b ==> (a ==> x) ==> (b ==> y) ==> (a /\\ x \\/ b /\\ y)"));
|miz});;

let PULL_CASES_THM_NZ = Miz3_inline.prove
 (`!a p p1 p2.
  (a <> &0) ==> ((a > &0 /\ (p <=> p1) \/ a < &0 /\ (p <=> p2)) <=>
   ((p <=> a > &0 /\ p1 \/ a < &0 /\ p2)))`,
(* {{{ Proof *)
   ("@binding:Rqe/signs_thms.ml:125:4:PULL_CASES_THM_NZ:0", {miz|!(a:real) (p:bool) (p1:bool) (p2:bool).
    (a:real) <> (real_of_num:num->real)0
    ==> ((real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
         (p:bool) = (p1:bool) \/
         (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
         (p:bool) = (p2:bool)) =
        (p:bool) =
        ((real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
         (p1:bool) \/
         (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
         (p2:bool)) [1]
proof
  !(p:bool) (p1:bool) (p2:bool) (a:real).
      ~((a:real) = (real_of_num:num->real)0)
      ==> ((real_gt:real->real->bool) (a:real)
           ((real_of_num:num->real)0) /\
           (p:bool) = (p1:bool) \/
           (real_lt:real->real->bool) (a:real)
           ((real_of_num:num->real)0) /\
           (p:bool) = (p2:bool)) =
          (p:bool) =
          ((real_gt:real->real->bool) (a:real)
           ((real_of_num:num->real)0) /\
           (p1:bool) \/
           (real_lt:real->real->bool) (a:real)
           ((real_of_num:num->real)0) /\
           (p2:bool)) [2]
  proof
    let p p1 p2 be bool;
    let a be real;
    assume ~((a:real) = (real_of_num:num->real)0) [3];
    ((real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (T:bool) = (T:bool) \/
     (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (T:bool) = (T:bool)) =
    (T:bool) =
    ((real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (T:bool) \/
     (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (T:bool)) [4] by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
    ((real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (T:bool) = (T:bool) \/
     (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (T:bool) = (F:bool)) =
    (T:bool) =
    ((real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (T:bool) \/
     (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (F:bool)) [5] by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
    ((real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (T:bool) = (F:bool) \/
     (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (T:bool) = (T:bool)) =
    (T:bool) =
    ((real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (F:bool) \/
     (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (T:bool)) [6] by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
    ((real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (T:bool) = (F:bool) \/
     (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (T:bool) = (F:bool)) =
    (T:bool) =
    ((real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (F:bool) \/
     (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (F:bool)) [7] by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),3;
    (real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) \/
    (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) [8]
      by MIZ3_HOL_CONTEXT [""] (TRY (then_ (POP_ASSUM MP_TAC) REAL_ARITH_TAC)),3;
    ((real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (F:bool) = (T:bool) \/
     (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (F:bool) = (T:bool)) =
    (F:bool) =
    ((real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (T:bool) \/
     (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (T:bool)) [9] by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,8;
    (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) =
    ~(real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) [10]
      by MIZ3_HOL_CONTEXT [""] (TRY (then_ (POP_ASSUM MP_TAC) REAL_ARITH_TAC)),3;
    ((real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (F:bool) = (T:bool) \/
     (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (F:bool) = (F:bool)) =
    (F:bool) =
    ((real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (T:bool) \/
     (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (F:bool)) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,10;
    (real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) =
    ~(real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) [12]
      by MIZ3_HOL_CONTEXT [""] (TRY (then_ (POP_ASSUM MP_TAC) REAL_ARITH_TAC)),3;
    ((real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (F:bool) = (F:bool) \/
     (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (F:bool) = (T:bool)) =
    (F:bool) =
    ((real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (F:bool) \/
     (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (T:bool)) [13]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,12;
    ((real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (F:bool) = (F:bool) \/
     (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (F:bool) = (F:bool)) =
    (F:bool) =
    ((real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (F:bool) \/
     (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (F:bool)) [14] by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),3,8;
    ((real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (p:bool) = (p1:bool) \/
     (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (p:bool) = (p2:bool)) =
    (p:bool) =
    ((real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (p1:bool) \/
     (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0) /\
     (p2:bool)) [15] by MIZ3_HOL_BRANCHES [""] 16 (MAP_EVERY BOOL_CASES_TAC
  [parse_term "p:bool";
  parse_term "p0:bool";
  parse_term "p1:bool";
  parse_term "p2:bool"]),3,4,5,6,7,4,5,6,7,9,11,13,14,9,11,13,14;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NEQ]),3,15;
  !(a:real) (p:bool) (p1:bool) (p2:bool).
      ~((a:real) = (real_of_num:num->real)0)
      ==> ((real_gt:real->real->bool) (a:real)
           ((real_of_num:num->real)0) /\
           (p:bool) = (p1:bool) \/
           (real_lt:real->real->bool) (a:real)
           ((real_of_num:num->real)0) /\
           (p:bool) = (p2:bool)) =
          (p:bool) =
          ((real_gt:real->real->bool) (a:real)
           ((real_of_num:num->real)0) /\
           (p1:bool) \/
           (real_lt:real->real->bool) (a:real)
           ((real_of_num:num->real)0) /\
           (p2:bool)) [16]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NEQ]),16;
|miz})
);;
(* }}} *)

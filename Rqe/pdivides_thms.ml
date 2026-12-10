let neg_odd_lem = prove_by_refinement(
  `!a n p c q d.
     (a pow n * p x = c x * q x + d x) ==>
     ODD n ==>
       ((-- a) pow n * p x = (-- c x) * q x + (-- d x))`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/pdivides_thms.ml:1:4:neg_odd_lem:0", {miz|parameter x be ?194113;
!(a:real) (n:num) (p:?194113->real) (c:?194113->real) 
    (q:?194113->real) (d:?194113->real).
    (real_mul:real->real->real)
    ((real_pow:real->num->real) (a:real) (n:num))
    ((p:?194113->real) (x:?194113)) =
    (real_add:real->real->real)
    ((real_mul:real->real->real) ((c:?194113->real) (x:?194113))
    ((q:?194113->real) (x:?194113)))
    ((d:?194113->real) (x:?194113))
    ==> (ODD:num->bool) (n:num)
    ==> (real_mul:real->real->real)
        ((real_pow:real->num->real) ((real_neg:real->real) (a:real))
        (n:num))
        ((p:?194113->real) (x:?194113)) =
        (real_add:real->real->real)
        ((real_mul:real->real->real)
         ((real_neg:real->real) ((c:?194113->real) (x:?194113)))
        ((q:?194113->real) (x:?194113)))
        ((real_neg:real->real) ((d:?194113->real) (x:?194113))) [1]
proof
  !(a:real) (n:num) (p:?194113->real) (c:?194113->real) 
      (q:?194113->real) (d:?194113->real).
      (ODD:num->bool) (n:num)
      ==> (real_mul:real->real->real)
          ((real_pow:real->num->real) (a:real) (n:num))
          ((p:?194113->real) (x:?194113)) =
          (real_add:real->real->real)
          ((real_mul:real->real->real) ((c:?194113->real) (x:?194113))
          ((q:?194113->real) (x:?194113)))
          ((d:?194113->real) (x:?194113))
      ==> (real_mul:real->real->real)
          ((real_pow:real->num->real) ((real_neg:real->real) (a:real))
          (n:num))
          ((p:?194113->real) (x:?194113)) =
          (real_add:real->real->real)
          ((real_mul:real->real->real)
           ((real_neg:real->real) ((c:?194113->real) (x:?194113)))
          ((q:?194113->real) (x:?194113)))
          ((real_neg:real->real) ((d:?194113->real) (x:?194113))) [2]
  proof
    let a be real;
    let n be num;
    let p c q d be ?194113->real;
    assume (ODD:num->bool) (n:num) [3];
    assume (real_mul:real->real->real)
           ((real_pow:real->num->real) (a:real) (n:num))
           ((p:?194113->real) (x:?194113)) =
           (real_add:real->real->real)
           ((real_mul:real->real->real) ((c:?194113->real) (x:?194113))
           ((q:?194113->real) (x:?194113)))
           ((d:?194113->real) (x:?194113)) [4];
    (real_lt:real->real->bool) (a:real) ((real_of_num:num->real)0)
    ==> (real_pow:real->num->real) ((real_neg:real->real) (a:real))
        (n:num) =
        (real_neg:real->real)
        ((real_pow:real->num->real) (a:real) (n:num)) [5]
    proof
      assume (real_lt:real->real->bool) (a:real)
             ((real_of_num:num->real)0) [6];
      (real_pow:real->num->real) ((real_neg:real->real) (a:real))
      (n:num) =
      (if (EVEN:num->bool) (n:num)
       then (real_pow:real->num->real) (a:real) (n:num)
       else (real_neg:real->real)
            ((real_pow:real->num->real) (a:real) (n:num)))
      ==> (real_pow:real->num->real) ((real_neg:real->real) (a:real))
          (n:num) =
          (real_neg:real->real)
          ((real_pow:real->num->real) (a:real) (n:num)) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [GSYM NOT_ODD]),4,3,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (ISPECL [parse_term "a:real"; parse_term "n:num"] REAL_POW_NEG)),4,3,6,7;
    (a:real) = (real_of_num:num->real)0 \/
    (real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0)
    ==> (real_pow:real->num->real) ((real_neg:real->real) (a:real))
        (n:num) =
        (real_neg:real->real)
        ((real_pow:real->num->real) (a:real) (n:num)) [8]
    proof
      assume (a:real) = (real_of_num:num->real)0 \/
             (real_gt:real->real->bool) (a:real)
             ((real_of_num:num->real)0) [9];
      (a:real) = (real_of_num:num->real)0
      ==> (real_pow:real->num->real) ((real_neg:real->real) (a:real))
          (n:num) =
          (real_neg:real->real)
          ((real_pow:real->num->real) (a:real) (n:num)) [10]
      proof
        assume (a:real) = (real_of_num:num->real)0 [11];
        ~((n:num) = 0) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [ODD]),4,3,11;
        ~((n:num) = 0)
        ==> (real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)0))
            (n:num) =
            (real_neg:real->real)
            ((real_pow:real->num->real) ((real_of_num:num->real)0)
            (n:num)) [13]
        proof
          assume ~((n:num) = 0) [14];
          ?(n':num). (n:num) = (SUC:num->num) (n':num) [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [num_CASES]),4,3,11,14;
          !(n':num).
              (n:num) = (SUC:num->num) (n':num)
              ==> (real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)0))
                  (n:num) =
                  (real_neg:real->real)
                  ((real_pow:real->num->real)
                   ((real_of_num:num->real)0)
                  (n:num)) [16]
          proof
            let n' be num;
            assume (n:num) = (SUC:num->num) (n':num) [17];
            (real_mul:real->real->real)
            ((real_neg:real->real) ((real_of_num:num->real)0))
            ((real_pow:real->num->real)
             ((real_neg:real->real) ((real_of_num:num->real)0))
            (n':num)) =
            (real_neg:real->real)
            ((real_mul:real->real->real) ((real_of_num:num->real)0)
            ((real_pow:real->num->real) ((real_of_num:num->real)0)
            (n':num))) [18]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REAL_ARITH_TAC),4,3,11,14,17;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [real_pow]),4,3,11,14,17,18;
          (?(n':num). (n:num) = (SUC:num->num) (n':num))
          ==> (real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)0))
              (n:num) =
              (real_neg:real->real)
              ((real_pow:real->num->real) ((real_of_num:num->real)0)
              (n:num)) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),4,3,11,14,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CLAIM (parse_term "?n'. n = SUC n'")),4,3,11,14,15,19;
        (real_pow:real->num->real)
        ((real_neg:real->real) ((real_of_num:num->real)0))
        (n:num) =
        (real_neg:real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)0) (n:num)) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CLAIM (parse_term "~(n = 0)")),4,3,11,12,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [real_pow]),4,3,11,20;
      (real_gt:real->real->bool) (a:real) ((real_of_num:num->real)0)
      ==> (real_pow:real->num->real) ((real_neg:real->real) (a:real))
          (n:num) =
          (real_neg:real->real)
          ((real_pow:real->num->real) (a:real) (n:num)) [21]
      proof
        assume (real_gt:real->real->bool) (a:real)
               ((real_of_num:num->real)0) [22];
        (real_pow:real->num->real) ((real_neg:real->real) (a:real))
        (n:num) =
        (if (EVEN:num->bool) (n:num)
         then (real_pow:real->num->real) (a:real) (n:num)
         else (real_neg:real->real)
              ((real_pow:real->num->real) (a:real) (n:num)))
        ==> (real_pow:real->num->real) ((real_neg:real->real) (a:real))
            (n:num) =
            (real_neg:real->real)
            ((real_pow:real->num->real) (a:real) (n:num)) [23]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [GSYM NOT_ODD]),4,3,22;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (ISPECL [parse_term "a:real"; parse_term "n:num"] REAL_POW_NEG)),4,3,22,23;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (POP_ASSUM DISJ_CASES_TAC),4,3,9,10,21;
    (real_pow:real->num->real) ((real_neg:real->real) (a:real)) (n:num) =
    (real_neg:real->real) ((real_pow:real->num->real) (a:real) (n:num)) [24]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (DISJ_CASES_TAC (ARITH_RULE (parse_term "a < &0 \\/ (a = &0) \\/ a > &0"))),4,3,5,8;
    (real_pow:real->num->real) ((real_neg:real->real) (a:real)) (n:num) =
    (real_neg:real->real) ((real_pow:real->num->real) (a:real) (n:num))
    ==> (real_mul:real->real->real)
        ((real_pow:real->num->real) ((real_neg:real->real) (a:real))
        (n:num))
        ((p:?194113->real) (x:?194113)) =
        (real_neg:real->real)
        ((real_add:real->real->real)
         ((real_mul:real->real->real) ((c:?194113->real) (x:?194113))
         ((q:?194113->real) (x:?194113)))
        ((d:?194113->real) (x:?194113))) [25]
    proof
      assume (real_pow:real->num->real)
             ((real_neg:real->real) (a:real))
             (n:num) =
             (real_neg:real->real)
             ((real_pow:real->num->real) (a:real) (n:num)) [26];
      (real_neg:real->real)
      ((real_mul:real->real->real)
       ((real_pow:real->num->real) (a:real) (n:num))
      ((p:?194113->real) (x:?194113))) =
      (real_neg:real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((c:?194113->real) (x:?194113))
       ((q:?194113->real) (x:?194113)))
      ((d:?194113->real) (x:?194113))) [27]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "(-- x = -- y) <=> (x = y)")]),4,3,26,4;
      (real_mul:real->real->real)
      ((real_neg:real->real)
      ((real_pow:real->num->real) (a:real) (n:num)))
      ((p:?194113->real) (x:?194113)) =
      (real_neg:real->real)
      ((real_add:real->real->real)
       ((real_mul:real->real->real) ((c:?194113->real) (x:?194113))
       ((q:?194113->real) (x:?194113)))
      ((d:?194113->real) (x:?194113))) [28]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "-- x * y = -- (x * y)")]),4,3,26,27;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,26,28;
    (real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_neg:real->real) (a:real))
    (n:num))
    ((p:?194113->real) (x:?194113)) =
    (real_neg:real->real)
    ((real_add:real->real->real)
     ((real_mul:real->real->real) ((c:?194113->real) (x:?194113))
     ((q:?194113->real) (x:?194113)))
    ((d:?194113->real) (x:?194113))) [29]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CLAIM (parse_term "-- a pow n = -- (a pow n)")),4,3,24,25;
    (real_mul:real->real->real)
    ((real_pow:real->num->real) ((real_neg:real->real) (a:real))
    (n:num))
    ((p:?194113->real) (x:?194113)) =
    (real_add:real->real->real)
    ((real_neg:real->real)
    ((real_mul:real->real->real) ((c:?194113->real) (x:?194113))
    ((q:?194113->real) (x:?194113))))
    ((real_neg:real->real) ((d:?194113->real) (x:?194113))) [30]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "-- x + -- y = -- (x + y)")]),4,3,29;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "-- x * y = -- (x * y)")]),4,3,30;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}))]);;

(* }}} *)

let mul_odd_lem = prove_by_refinement(
  `!a n p c q d.
     (a pow n * p x = c x * q x + d x) ==>
     ODD n ==>
       ((a * a pow n) * p x = (a * c x) * q x + (a * d x))`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/pdivides_thms.ml:37:4:mul_odd_lem:0", {miz|parameter x be ?194225;
forall a n p c q d.
    a pow n * p x = c x * q x + d x
    ==> ODD n
    ==> (a * a pow n) * p x = (a * c x) * q x + a * d x
proof
  let a be real;
  let n be num;
  let p c q d be ?194225->real;
  assume a pow n * p x = c x * q x + d x [hyp];
  assume ODD n [hyp2];
  a * a pow n * p x = a * c x * q x + a * d x [sufficient]
  proof
    a * a pow n * p x = a * (c x * q x + d x) [sufficient2] by (AP_TERM_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC), hyp, hyp2;
  qed by REWRITE_TAC [REAL_ARITH (parse_term "a * x + a *  y = a *  (x + y)")], sufficient2;
qed by REWRITE_TAC [REAL_ARITH (parse_term "(a * x) * y = a * (x * y)")], sufficient;
|miz}))]);;
(* }}} *)

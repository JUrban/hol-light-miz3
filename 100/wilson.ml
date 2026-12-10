(* ========================================================================= *)
(* Wilson's theorem.                                                         *)
(* ========================================================================= *)

needs "Library/prime.ml";;
needs "Library/pocklington.ml";;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Factorial in terms of products.                                           *)
(* ------------------------------------------------------------------------- *)

let FACT_NPRODUCT = Miz3_inline.prove
 (`!n. FACT(n) = nproduct(1..n) (\i. i)`,
  ("@binding:100/wilson.ml:14:4:FACT_NPRODUCT:0", {miz|!(n:num).
    (FACT:num->num) (n:num) =
    (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num). (i:num)) [1]
proof
  (FACT:num->num) 0 =
  (nproduct:(num->bool)->(num->num)->num) (1..0) (\(i:num). (i:num)) [2]
    by REWRITE_TAC [FACT; NUMSEG_CLAUSES; ARITH; NPRODUCT_CLAUSES];
  !(n:num).
      (FACT:num->num) (n:num) =
      (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
      (\(i:num). (i:num))
      ==> (FACT:num->num) ((SUC:num->num) (n:num)) =
          (nproduct:(num->bool)->(num->num)->num)
          (1..(SUC:num->num) (n:num))
          (\(i:num). (i:num)) [3]
  proof
    let n be num;
    assume (FACT:num->num) (n:num) =
           (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
           (\(i:num). (i:num)) [4];
    (SUC:num->num) (n:num) *
    (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num). (i:num)) =
    (if 1 <= (SUC:num->num) (n:num) /\
        (SUC:num->num) (n:num) <= (n:num)
     then (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
          (\(i:num). (i:num))
     else (SUC:num->num) (n:num) *
          (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
          (\(i:num). (i:num))) [5]
      by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),4;
    (SUC:num->num) (n:num) *
    (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num). (i:num)) =
    (if (SUC:num->num) (n:num) IN 1..(n:num)
     then (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
          (\(i:num). (i:num))
     else (SUC:num->num) (n:num) *
          (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
          (\(i:num). (i:num))) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN_NUMSEG]),4,5;
    (SUC:num->num) (n:num) * (FACT:num->num) (n:num) =
    (nproduct:(num->bool)->(num->num)->num)
    (if 1 <= (SUC:num->num) (n:num)
     then (SUC:num->num) (n:num) INSERT (1..(n:num))
     else 1..(n:num))
    (\(i:num). (i:num)) [7]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC
  [ARITH_RULE (parse_term "1 <= SUC n"); NPRODUCT_CLAUSES; FINITE_NUMSEG]),4,6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FACT; NUMSEG_CLAUSES; ARITH; NPRODUCT_CLAUSES]),4,7;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let FACT_NPRODUCT_ALT = Miz3_inline.prove
 (`!n. FACT(n) = nproduct(2..n) (\i. i)`,
  ("@binding:100/wilson.ml:21:4:FACT_NPRODUCT_ALT:0", {miz|!(n:num).
    (FACT:num->num) (n:num) =
    (nproduct:(num->bool)->(num->num)->num) (2..(n:num))
    (\(i:num). (i:num)) [1]
proof
  let n be num;
  (n:num) = 0
  ==> (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
      (\(i:num). (i:num)) =
      (nproduct:(num->bool)->(num->num)->num) (2..(n:num))
      (\(i:num). (i:num)) [2]
  proof
    assume (n:num) = 0 [3];
    (nproduct:(num->bool)->(num->num)->num)
    (if (SUC:num->num) 0 = 0 then {0} else {})
    (\(i:num). (i:num)) =
    (nproduct:(num->bool)->(num->num)->num) (if 2 = 0 then {0} else {})
    (\(i:num). (i:num)) [4]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ARITH; NPRODUCT_CLAUSES; FACT]),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [num_CONV (parse_term "1"); NUMSEG_CLAUSES]),3,4;
  1 <= (n:num)
  ==> (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
      (\(i:num). (i:num)) =
      (nproduct:(num->bool)->(num->num)->num) (2..(n:num))
      (\(i:num). (i:num)) [5]
  proof
    assume 1 <= (n:num) [6];
    (if 1 + 1 <= 1 /\ 1 <= (n:num)
     then (nproduct:(num->bool)->(num->num)->num) (1 + 1..(n:num))
          (\(i:num). (i:num))
     else (nproduct:(num->bool)->(num->num)->num) (1 + 1..(n:num))
          (\(i:num). (i:num))) =
    (nproduct:(num->bool)->(num->num)->num) (2..(n:num))
    (\(i:num). (i:num)) [7] by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),6;
    (nproduct:(num->bool)->(num->num)->num) (1 INSERT (1 + 1..(n:num)))
    (\(i:num). (i:num)) =
    (nproduct:(num->bool)->(num->num)->num) (2..(n:num))
    (\(i:num). (i:num)) [8]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [NPRODUCT_CLAUSES; FINITE_NUMSEG; IN_NUMSEG; MULT_CLAUSES]),6,7;
    (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
    (\(i:num). (i:num)) =
    (nproduct:(num->bool)->(num->num)->num) (2..(n:num))
    (\(i:num). (i:num)) [9]
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [GSYM NUMSEG_LREC]),6,8;
    (nproduct:(num->bool)->(num->num)->num) ((SUC:num->num) 0..(n:num))
    (\(i:num). (i:num)) =
    (nproduct:(num->bool)->(num->num)->num) (2..(n:num))
    (\(i:num). (i:num)) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ARITH; NPRODUCT_CLAUSES; FACT]),6,9;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [num_CONV (parse_term "1"); NUMSEG_CLAUSES]),6,10;
  (nproduct:(num->bool)->(num->num)->num) (1..(n:num))
  (\(i:num). (i:num)) =
  (nproduct:(num->bool)->(num->num)->num) (2..(n:num))
  (\(i:num). (i:num)) [11]
    by MIZ3_HOL_BRANCHES [] 2 (DISJ_CASES_TAC (ARITH_RULE (parse_term "n = 0 \\/ 1 <= n"))),2,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FACT_NPRODUCT]),11;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* General "pairing up" theorem for products.                                *)
(* ------------------------------------------------------------------------- *)

let NPRODUCT_PAIRUP_INDUCT = Miz3_inline.prove
 (`!f r n s. FINITE s /\ CARD s = n /\
             (!x:A. x IN s ==> ?!y. y IN s /\ ~(y = x) /\
                                    (f(x) * f(y) == 1) (mod r))
             ==> (nproduct s f == 1) (mod r)`,
  ("@binding:100/wilson.ml:35:4:NPRODUCT_PAIRUP_INDUCT:0", {miz|!(f:A->num) (r:num) (n:num) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (CARD:(A->bool)->num) (s:A->bool) = (n:num) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (?!(y:A).
                  (y:A) IN (s:A->bool) /\
                  ~((y:A) = (x:A)) /\
                  ((f:A->num) (x:A) * (f:A->num) (y:A) == 1)
                  ((num_mod:num->num->num->bool) (r:num))))
    ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) ==
         1)
        ((num_mod:num->num->num->bool) (r:num)) [1]
proof
  let f be A->num;
  !(r:num) (n:num) (s:A->bool).
      (FINITE:(A->bool)->bool) (s:A->bool) /\
      (CARD:(A->bool)->num) (s:A->bool) = (n:num) /\
      (!(x:A).
           (x:A) IN (s:A->bool)
           ==> (?!(y:A).
                    (y:A) IN (s:A->bool) /\
                    ~((y:A) = (x:A)) /\
                    ((f:A->num) (x:A) * (f:A->num) (y:A) == 1)
                    ((num_mod:num->num->num->bool) (r:num))))
      ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) ==
           1)
          ((num_mod:num->num->num->bool) (r:num)) [2]
  proof
    let r be num;
    !(n:num).
        (!(m:num).
             (m:num) < (n:num)
             ==> (!(s:A->bool).
                      (FINITE:(A->bool)->bool) (s:A->bool) /\
                      (CARD:(A->bool)->num) (s:A->bool) = (m:num) /\
                      (!(x:A).
                           (x:A) IN (s:A->bool)
                           ==> (?!(y:A).
                                    (y:A) IN (s:A->bool) /\
                                    ~((y:A) = (x:A)) /\
                                    ((f:A->num) (x:A) *
                                     (f:A->num) (y:A) ==
                                     1)
                                    ((num_mod:num->num->num->bool)
                                    (r:num))))
                      ==> ((nproduct:(A->bool)->(A->num)->num)
                           (s:A->bool)
                           (f:A->num) ==
                           1)
                          ((num_mod:num->num->num->bool) (r:num))))
        ==> (!(s:A->bool).
                 (FINITE:(A->bool)->bool) (s:A->bool) /\
                 (CARD:(A->bool)->num) (s:A->bool) = (n:num) /\
                 (!(x:A).
                      (x:A) IN (s:A->bool)
                      ==> (?!(y:A).
                               (y:A) IN (s:A->bool) /\
                               ~((y:A) = (x:A)) /\
                               ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                                1)
                               ((num_mod:num->num->num->bool) (r:num))))
                 ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                      (f:A->num) ==
                      1)
                     ((num_mod:num->num->num->bool) (r:num))) [3]
    proof
      let n be num;
      (!(m:num).
           (m:num) < (n:num)
           ==> (!(s:A->bool).
                    (FINITE:(A->bool)->bool) (s:A->bool) /\
                    (CARD:(A->bool)->num) (s:A->bool) = (m:num) /\
                    (!(x:A).
                         (x:A) IN (s:A->bool)
                         ==> (?!(y:A).
                                  (y:A) IN (s:A->bool) /\
                                  ~((y:A) = (x:A)) /\
                                  ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                                   1)
                                  ((num_mod:num->num->num->bool)
                                  (r:num))))
                    ==> ((nproduct:(A->bool)->(A->num)->num)
                         (s:A->bool)
                         (f:A->num) ==
                         1)
                        ((num_mod:num->num->num->bool) (r:num))))
      ==> (!(s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool) /\
               (CARD:(A->bool)->num) (s:A->bool) = (n:num) /\
               (!(x:A).
                    (x:A) IN (s:A->bool)
                    ==> (?!(y:A).
                             (y:A) IN (s:A->bool) /\
                             ~((y:A) = (x:A)) /\
                             ((f:A->num) (x:A) * (f:A->num) (y:A) == 1)
                             ((num_mod:num->num->num->bool) (r:num))))
               ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                    (f:A->num) ==
                    1)
                   ((num_mod:num->num->num->bool) (r:num))) [4]
      proof
        assume !(m:num).
                   (m:num) < (n:num)
                   ==> (!(s:A->bool).
                            (FINITE:(A->bool)->bool) (s:A->bool) /\
                            (CARD:(A->bool)->num) (s:A->bool) = (m:num) /\
                            (!(x:A).
                                 (x:A) IN (s:A->bool)
                                 ==> (?!(y:A).
                                          (y:A) IN (s:A->bool) /\
                                          ~((y:A) = (x:A)) /\
                                          ((f:A->num) (x:A) *
                                           (f:A->num) (y:A) ==
                                           1)
                                          ((num_mod:num->num->num->bool)
                                          (r:num))))
                            ==> ((nproduct:(A->bool)->(A->num)->num)
                                 (s:A->bool)
                                 (f:A->num) ==
                                 1)
                                ((num_mod:num->num->num->bool) (r:num))) [5];
        !(s:A->bool).
            (FINITE:(A->bool)->bool) (s:A->bool) /\
            (CARD:(A->bool)->num) (s:A->bool) = (n:num) /\
            (!(x:A).
                 (x:A) IN (s:A->bool)
                 ==> (?!(y:A).
                          (y:A) IN (s:A->bool) /\
                          ~((y:A) = (x:A)) /\
                          ((f:A->num) (x:A) * (f:A->num) (y:A) == 1)
                          ((num_mod:num->num->num->bool) (r:num))))
            ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                 (f:A->num) ==
                 1)
                ((num_mod:num->num->num->bool) (r:num)) [6]
        proof
          let s be A->bool;
          (s:A->bool) = {}
          ==> (FINITE:(A->bool)->bool) (s:A->bool) /\
              (CARD:(A->bool)->num) (s:A->bool) = (n:num) /\
              (!(x:A).
                   (x:A) IN (s:A->bool)
                   ==> (?!(y:A).
                            (y:A) IN (s:A->bool) /\
                            ~((y:A) = (x:A)) /\
                            ((f:A->num) (x:A) * (f:A->num) (y:A) == 1)
                            ((num_mod:num->num->num->bool) (r:num))))
          ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
               (f:A->num) ==
               1)
              ((num_mod:num->num->num->bool) (r:num)) [7]
          proof
            assume (s:A->bool) = {} [8];
          qed
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [NPRODUCT_CLAUSES; CONG_REFL]),5,8;
          ~((s:A->bool) = {})
          ==> (FINITE:(A->bool)->bool) (s:A->bool) /\
              (CARD:(A->bool)->num) (s:A->bool) = (n:num) /\
              (!(x:A).
                   (x:A) IN (s:A->bool)
                   ==> (?!(y:A).
                            (y:A) IN (s:A->bool) /\
                            ~((y:A) = (x:A)) /\
                            ((f:A->num) (x:A) * (f:A->num) (y:A) == 1)
                            ((num_mod:num->num->num->bool) (r:num))))
          ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
               (f:A->num) ==
               1)
              ((num_mod:num->num->num->bool) (r:num)) [9]
          proof
            assume ~((s:A->bool) = {}) [10];
            (!(x:A).
                 (x:A) IN (s:A->bool)
                 ==> (?!(y:A).
                          (y:A) IN (s:A->bool) /\
                          ~((y:A) = (x:A)) /\
                          ((f:A->num) (x:A) * (f:A->num) (y:A) == 1)
                          ((num_mod:num->num->num->bool) (r:num))))
            ==> (CARD:(A->bool)->num) (s:A->bool) = (n:num)
            ==> (FINITE:(A->bool)->bool) (s:A->bool)
            ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                 (f:A->num) ==
                 1)
                ((num_mod:num->num->num->bool) (r:num)) [11]
            proof
              assume !(x:A).
                         (x:A) IN (s:A->bool)
                         ==> (?!(y:A).
                                  (y:A) IN (s:A->bool) /\
                                  ~((y:A) = (x:A)) /\
                                  ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                                   1)
                                  ((num_mod:num->num->num->bool)
                                  (r:num))) [12];
              assume (CARD:(A->bool)->num) (s:A->bool) = (n:num) [13];
              assume (FINITE:(A->bool)->bool) (s:A->bool) [14];
              (n:num) = 0
              ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                   (f:A->num) ==
                   1)
                  ((num_mod:num->num->num->bool) (r:num)) [15]
              proof
                assume (n:num) = 0 [16];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CARD_EQ_0]),5,10,14,13,12,16;
              ~((n:num) = 0)
              ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                   (f:A->num) ==
                   1)
                  ((num_mod:num->num->num->bool) (r:num)) [17]
              proof
                assume ~((n:num) = 0) [18];
                !(a:A).
                    (a:A) IN (s:A->bool)
                    ==> ((nproduct:(A->bool)->(A->num)->num)
                         (s:A->bool)
                         (f:A->num) ==
                         1)
                        ((num_mod:num->num->num->bool) (r:num)) [19]
                proof
                  let a be A;
                  assume (a:A) IN (s:A->bool) [20];
                  !(b:A).
                      (!(y':A).
                           (y':A) IN (s:A->bool) /\
                           ~((y':A) = (a:A)) /\
                           ((f:A->num) (a:A) * (f:A->num) (y':A) == 1)
                           ((num_mod:num->num->num->bool) (r:num))
                           ==> (y':A) = (b:A))
                      ==> ((f:A->num) (a:A) * (f:A->num) (b:A) == 1)
                          ((num_mod:num->num->num->bool) (r:num))
                      ==> ~((b:A) = (a:A))
                      ==> (b:A) IN (s:A->bool)
                      ==> (!(s:A->bool).
                               (FINITE:(A->bool)->bool) (s:A->bool) /\
                               (CARD:(A->bool)->num) (s:A->bool) =
                               (n:num) - 2 /\
                               (!(x:A).
                                    (x:A) IN (s:A->bool)
                                    ==> (?(y:A).
                                             ((y:A) IN (s:A->bool) /\
                                              ~((y:A) = (x:A)) /\
                                              ((f:A->num) (x:A) *
                                               (f:A->num) (y:A) ==
                                               1)
                                              ((num_mod:num->num->num->bool)
                                              (r:num))) /\
                                             (!(y':A).
                                                  (y':A) IN (s:A->bool) /\
                                                  ~((y':A) = (x:A)) /\
                                                  ((f:A->num) (x:A) *
                                                   (f:A->num) (y':A) ==
                                                   1)
                                                  ((num_mod:num->num->num->bool)
                                                  (r:num))
                                                  ==> 
                                                  (y':A) = (y:A))))
                               ==> ((nproduct:(A->bool)->(A->num)->num)
                                    (s:A->bool)
                                    (f:A->num) ==
                                    1)
                                   ((num_mod:num->num->num->bool)
                                   (r:num)))
                      ==> ((nproduct:(A->bool)->(A->num)->num)
                           (s:A->bool)
                           (f:A->num) ==
                           1)
                          ((num_mod:num->num->num->bool) (r:num)) [21]
                  proof
                    let b be A;
                    assume !(y':A).
                               (y':A) IN (s:A->bool) /\
                               ~((y':A) = (a:A)) /\
                               ((f:A->num) (a:A) * (f:A->num) (y':A) ==
                                1)
                               ((num_mod:num->num->num->bool) (r:num))
                               ==> (y':A) = (b:A) [22];
                    assume ((f:A->num) (a:A) * (f:A->num) (b:A) == 1)
                           ((num_mod:num->num->num->bool) (r:num)) [23];
                    assume ~((b:A) = (a:A)) [24];
                    assume (b:A) IN (s:A->bool) [25];
                    (n:num) - 1 - 1 = (n:num) - 2 [26]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),5,14,13,12,18,20,25,24,23,22;
                    !(x:A).
                        ((x:A) IN (s:A->bool) /\ ~((x:A) = (a:A))) /\
                        ~((x:A) = (b:A))
                        ==> (?(y:A).
                                 ((((y:A) IN (s:A->bool) /\
                                    ~((y:A) = (a:A))) /\
                                   ~((y:A) = (b:A))) /\
                                  ~((y:A) = (x:A)) /\
                                  ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                                   1)
                                  ((num_mod:num->num->num->bool)
                                  (r:num))) /\
                                 (!(y':A).
                                      (((y':A) IN (s:A->bool) /\
                                        ~((y':A) = (a:A))) /\
                                       ~((y':A) = (b:A))) /\
                                      ~((y':A) = (x:A)) /\
                                      ((f:A->num) (x:A) *
                                       (f:A->num) (y':A) ==
                                       1)
                                      ((num_mod:num->num->num->bool)
                                      (r:num))
                                      ==> (y':A) = (y:A))) [27]
                    proof
                      let x be A;
                      ~((x:A) = (b:A))
                      ==> ~((x:A) = (a:A))
                      ==> (x:A) IN (s:A->bool)
                      ==> (?(y:A).
                               ((((y:A) IN (s:A->bool) /\
                                  ~((y:A) = (a:A))) /\
                                 ~((y:A) = (b:A))) /\
                                ~((y:A) = (x:A)) /\
                                ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                                 1)
                                ((num_mod:num->num->num->bool) (r:num))) /\
                               (!(y':A).
                                    (((y':A) IN (s:A->bool) /\
                                      ~((y':A) = (a:A))) /\
                                     ~((y':A) = (b:A))) /\
                                    ~((y':A) = (x:A)) /\
                                    ((f:A->num) (x:A) *
                                     (f:A->num) (y':A) ==
                                     1)
                                    ((num_mod:num->num->num->bool)
                                    (r:num))
                                    ==> (y':A) = (y:A))) [28]
                      proof
                        assume ~((x:A) = (b:A)) [29];
                        assume ~((x:A) = (a:A)) [30];
                        assume (x:A) IN (s:A->bool) [31];
                        !(y:A).
                            ((y:A) IN (s:A->bool) /\
                             ~((y:A) = (x:A)) /\
                             ((f:A->num) (x:A) * (f:A->num) (y:A) == 1)
                             ((num_mod:num->num->num->bool) (r:num))) /\
                            (!(y':A).
                                 (y':A) IN (s:A->bool) /\
                                 ~((y':A) = (x:A)) /\
                                 ((f:A->num) (x:A) * (f:A->num) (y':A) ==
                                  1)
                                 ((num_mod:num->num->num->bool)
                                 (r:num))
                                 ==> (y':A) = (y:A))
                            ==> ((((y:A) IN (s:A->bool) /\
                                   ~((y:A) = (a:A))) /\
                                  ~((y:A) = (b:A))) /\
                                 ~((y:A) = (x:A)) /\
                                 ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                                  1)
                                 ((num_mod:num->num->num->bool)
                                 (r:num))) /\
                                (!(y':A).
                                     (((y':A) IN (s:A->bool) /\
                                       ~((y':A) = (a:A))) /\
                                      ~((y':A) = (b:A))) /\
                                     ~((y':A) = (x:A)) /\
                                     ((f:A->num) (x:A) *
                                      (f:A->num) (y':A) ==
                                      1)
                                     ((num_mod:num->num->num->bool)
                                     (r:num))
                                     ==> (y':A) = (y:A)) [32]
                        proof
                          let y be A;
                          (!(y':A).
                               (y':A) IN (s:A->bool) /\
                               ~((y':A) = (x:A)) /\
                               ((f:A->num) (x:A) * (f:A->num) (y':A) ==
                                1)
                               ((num_mod:num->num->num->bool) (r:num))
                               ==> (y':A) = (y:A))
                          ==> ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                               1)
                              ((num_mod:num->num->num->bool) (r:num))
                          ==> ~((y:A) = (x:A))
                          ==> (y:A) IN (s:A->bool)
                          ==> ((((y:A) IN (s:A->bool) /\
                                 ~((y:A) = (a:A))) /\
                                ~((y:A) = (b:A))) /\
                               ~((y:A) = (x:A)) /\
                               ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                                1)
                               ((num_mod:num->num->num->bool) (r:num))) /\
                              (!(y':A).
                                   (((y':A) IN (s:A->bool) /\
                                     ~((y':A) = (a:A))) /\
                                    ~((y':A) = (b:A))) /\
                                   ~((y':A) = (x:A)) /\
                                   ((f:A->num) (x:A) *
                                    (f:A->num) (y':A) ==
                                    1)
                                   ((num_mod:num->num->num->bool)
                                   (r:num))
                                   ==> (y':A) = (y:A)) [33]
                          proof
                            assume !(y':A).
                                       (y':A) IN (s:A->bool) /\
                                       ~((y':A) = (x:A)) /\
                                       ((f:A->num) (x:A) *
                                        (f:A->num) (y':A) ==
                                        1)
                                       ((num_mod:num->num->num->bool)
                                       (r:num))
                                       ==> (y':A) = (y:A) [34];
                            assume ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                                    1)
                                   ((num_mod:num->num->num->bool)
                                   (r:num)) [35];
                            assume ~((y:A) = (x:A)) [36];
                            assume (y:A) IN (s:A->bool) [37];
                            (!(y':A).
                                 (y':A) IN (s:A->bool) /\
                                 ~((y':A) = (x:A)) /\
                                 ((f:A->num) (x:A) * (f:A->num) (y':A) ==
                                  1)
                                 ((num_mod:num->num->num->bool)
                                 (r:num))
                                 ==> (y':A) = (a:A))
                            ==> ((f:A->num) (x:A) * (f:A->num) (a:A) ==
                                 1)
                                ((num_mod:num->num->num->bool) (r:num))
                            ==> ~((a:A) = (x:A))
                            ==> (F:bool) [38]
                            proof
                              assume !(y':A).
                                         (y':A) IN (s:A->bool) /\
                                         ~((y':A) = (x:A)) /\
                                         ((f:A->num) (x:A) *
                                          (f:A->num) (y':A) ==
                                          1)
                                         ((num_mod:num->num->num->bool)
                                         (r:num))
                                         ==> (y':A) = (a:A) [39];
                              assume ((f:A->num) (x:A) *
                                      (f:A->num) (a:A) ==
                                      1)
                                     ((num_mod:num->num->num->bool)
                                     (r:num)) [40];
                              assume ~((a:A) = (x:A)) [41];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MULT_SYM]),5,14,13,12,18,20,25,24,23,22,31,30,29,20,41,40,39;
                            ~((y:A) = (a:A)) [42]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),5,14,13,12,18,20,25,24,23,22,31,30,29,37,36,35,34,38;
                            (!(y':A).
                                 (y':A) IN (s:A->bool) /\
                                 ~((y':A) = (x:A)) /\
                                 ((f:A->num) (x:A) * (f:A->num) (y':A) ==
                                  1)
                                 ((num_mod:num->num->num->bool)
                                 (r:num))
                                 ==> (y':A) = (b:A))
                            ==> ((f:A->num) (x:A) * (f:A->num) (b:A) ==
                                 1)
                                ((num_mod:num->num->num->bool) (r:num))
                            ==> ~((b:A) = (x:A))
                            ==> (F:bool) [43]
                            proof
                              assume !(y':A).
                                         (y':A) IN (s:A->bool) /\
                                         ~((y':A) = (x:A)) /\
                                         ((f:A->num) (x:A) *
                                          (f:A->num) (y':A) ==
                                          1)
                                         ((num_mod:num->num->num->bool)
                                         (r:num))
                                         ==> (y':A) = (b:A) [44];
                              assume ((f:A->num) (x:A) *
                                      (f:A->num) (b:A) ==
                                      1)
                                     ((num_mod:num->num->num->bool)
                                     (r:num)) [45];
                              assume ~((b:A) = (x:A)) [46];
                              (((a:A) IN (s:A->bool) /\
                                ~((a:A) = (b:A)) /\
                                ((f:A->num) (b:A) * (f:A->num) (a:A) ==
                                 1)
                                ((num_mod:num->num->num->bool) (r:num))) /\
                               (x:A) IN (s:A->bool) /\
                               ~((x:A) = (b:A)) /\
                               ((f:A->num) (b:A) * (f:A->num) (x:A) ==
                                1)
                               ((num_mod:num->num->num->bool) (r:num))
                               ==> (a:A) = (x:A))
                              ==> (F:bool) [47]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [MULT_SYM]),5,14,13,18,20,25,24,23,22,31,30,29,25,46,45,44;
                              ~((?(y:A).
                                     (y:A) IN (s:A->bool) /\
                                     ~((y:A) = (b:A)) /\
                                     ((f:A->num) (b:A) *
                                      (f:A->num) (y:A) ==
                                      1)
                                     ((num_mod:num->num->num->bool)
                                     (r:num))) /\
                                (!(y:A) (x':A).
                                     ((y:A) IN (s:A->bool) /\
                                      ~((y:A) = (b:A)) /\
                                      ((f:A->num) (b:A) *
                                       (f:A->num) (y:A) ==
                                       1)
                                      ((num_mod:num->num->num->bool)
                                      (r:num))) /\
                                     (x':A) IN (s:A->bool) /\
                                     ~((x':A) = (b:A)) /\
                                     ((f:A->num) (b:A) *
                                      (f:A->num) (x':A) ==
                                      1)
                                     ((num_mod:num->num->num->bool)
                                     (r:num))
                                     ==> (y:A) = (x':A))) [48]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (SPECL [parse_term "a:A"; parse_term "x:A"])) CONJUNCT2)),5,14,13,18,20,25,24,23,22,31,30,29,25,46,45,44,47;
                              (?!(y:A).
                                   (y:A) IN (s:A->bool) /\
                                   ~((y:A) = (b:A)) /\
                                   ((f:A->num) (b:A) * (f:A->num) (y:A) ==
                                    1)
                                   ((num_mod:num->num->num->bool)
                                   (r:num)))
                              ==> (F:bool) [49]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_UNIQUE_THM]),5,14,13,18,20,25,24,23,22,31,30,29,25,46,45,44,48;
                              (F:bool) [50]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (C MATCH_MP (ASSUME (parse_term "(b:A) IN s"))))),5,14,13,12,18,20,25,24,23,22,31,30,29,25,46,45,44,49;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,14,13,12,18,20,25,24,23,22,31,30,29,25,46,45,44,50;
                            ~((y:A) = (b:A)) [51]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),5,14,13,12,18,20,25,24,23,22,31,30,29,37,36,35,34,43;
                            ~((y:A) = (a:A)) /\ ~((y:A) = (b:A)) [52]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,14,13,12,18,20,25,24,23,22,31,30,29,37,36,35,34,42,51;
                            (((y:A) IN (s:A->bool) /\ ~((y:A) = (a:A))) /\
                             ~((y:A) = (b:A))) /\
                            ~((y:A) = (x:A)) /\
                            ((f:A->num) (x:A) * (f:A->num) (y:A) == 1)
                            ((num_mod:num->num->num->bool) (r:num)) [53]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,14,13,12,18,20,25,24,23,22,31,30,29,37,36,35,34,52;
                            !(y':A).
                                (((y':A) IN (s:A->bool) /\
                                  ~((y':A) = (a:A))) /\
                                 ~((y':A) = (b:A))) /\
                                ~((y':A) = (x:A)) /\
                                ((f:A->num) (x:A) * (f:A->num) (y':A) ==
                                 1)
                                ((num_mod:num->num->num->bool) (r:num))
                                ==> (y':A) = (y:A) [54]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,14,13,12,18,20,25,24,23,22,31,30,29,37,36,35,34;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,14,13,12,18,20,25,24,23,22,31,30,29,37,36,35,34,53,54;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,14,13,12,18,20,25,24,23,22,31,30,29,33;
                        (?(y:A).
                             ((y:A) IN (s:A->bool) /\
                              ~((y:A) = (x:A)) /\
                              ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                               1)
                              ((num_mod:num->num->num->bool) (r:num))) /\
                             (!(y':A).
                                  (y':A) IN (s:A->bool) /\
                                  ~((y':A) = (x:A)) /\
                                  ((f:A->num) (x:A) * (f:A->num) (y':A) ==
                                   1)
                                  ((num_mod:num->num->num->bool)
                                  (r:num))
                                  ==> (y':A) = (y:A)))
                        ==> (?(y:A).
                                 ((((y:A) IN (s:A->bool) /\
                                    ~((y:A) = (a:A))) /\
                                   ~((y:A) = (b:A))) /\
                                  ~((y:A) = (x:A)) /\
                                  ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                                   1)
                                  ((num_mod:num->num->num->bool)
                                  (r:num))) /\
                                 (!(y':A).
                                      (((y':A) IN (s:A->bool) /\
                                        ~((y':A) = (a:A))) /\
                                       ~((y':A) = (b:A))) /\
                                      ~((y':A) = (x:A)) /\
                                      ((f:A->num) (x:A) *
                                       (f:A->num) (y':A) ==
                                       1)
                                      ((num_mod:num->num->num->bool)
                                      (r:num))
                                      ==> (y':A) = (y:A))) [55]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),5,14,13,12,18,20,25,24,23,22,31,30,29,32;
                        (?!(y:A).
                             (y:A) IN (s:A->bool) /\
                             ~((y:A) = (x:A)) /\
                             ((f:A->num) (x:A) * (f:A->num) (y:A) == 1)
                             ((num_mod:num->num->num->bool) (r:num)))
                        ==> (?(y:A).
                                 ((((y:A) IN (s:A->bool) /\
                                    ~((y:A) = (a:A))) /\
                                   ~((y:A) = (b:A))) /\
                                  ~((y:A) = (x:A)) /\
                                  ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                                   1)
                                  ((num_mod:num->num->num->bool)
                                  (r:num))) /\
                                 (!(y':A).
                                      (((y':A) IN (s:A->bool) /\
                                        ~((y':A) = (a:A))) /\
                                       ~((y':A) = (b:A))) /\
                                      ~((y':A) = (x:A)) /\
                                      ((f:A->num) (x:A) *
                                       (f:A->num) (y':A) ==
                                       1)
                                      ((num_mod:num->num->num->bool)
                                      (r:num))
                                      ==> (y':A) = (y:A))) [56]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_UNIQUE]),5,14,13,12,18,20,25,24,23,22,31,30,29,55;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (C MATCH_MP (ASSUME (parse_term "(x:A) IN s"))))),5,14,13,12,18,20,25,24,23,22,31,30,29,56;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,14,13,12,18,20,25,24,23,22,28;
                    (n:num) - 1 - 1 = (n:num) - 2 /\
                    (!(x:A).
                         ((x:A) IN (s:A->bool) /\ ~((x:A) = (a:A))) /\
                         ~((x:A) = (b:A))
                         ==> (?(y:A).
                                  ((((y:A) IN (s:A->bool) /\
                                     ~((y:A) = (a:A))) /\
                                    ~((y:A) = (b:A))) /\
                                   ~((y:A) = (x:A)) /\
                                   ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                                    1)
                                   ((num_mod:num->num->num->bool)
                                   (r:num))) /\
                                  (!(y':A).
                                       (((y':A) IN (s:A->bool) /\
                                         ~((y':A) = (a:A))) /\
                                        ~((y':A) = (b:A))) /\
                                       ~((y':A) = (x:A)) /\
                                       ((f:A->num) (x:A) *
                                        (f:A->num) (y':A) ==
                                        1)
                                       ((num_mod:num->num->num->bool)
                                       (r:num))
                                       ==> (y':A) = (y:A)))) [57]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,14,13,12,18,20,25,24,23,22,26,27;
                    (if (b:A) IN (s:A->bool) DELETE (a:A)
                     then (if (a:A) IN (s:A->bool)
                           then (CARD:(A->bool)->num) (s:A->bool) - 1
                           else (CARD:(A->bool)->num) (s:A->bool)) -
                          1
                     else if (a:A) IN (s:A->bool)
                          then (CARD:(A->bool)->num) (s:A->bool) - 1
                          else (CARD:(A->bool)->num) (s:A->bool)) =
                    (n:num) - 2 /\
                    (!(x:A).
                         (x:A) IN (s:A->bool) DELETE (a:A) DELETE (b:A)
                         ==> (?(y:A).
                                  ((y:A) IN
                                   (s:A->bool) DELETE
                                   (a:A) DELETE
                                   (b:A) /\
                                   ~((y:A) = (x:A)) /\
                                   ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                                    1)
                                   ((num_mod:num->num->num->bool)
                                   (r:num))) /\
                                  (!(y':A).
                                       (y':A) IN
                                       (s:A->bool) DELETE
                                       (a:A) DELETE
                                       (b:A) /\
                                       ~((y':A) = (x:A)) /\
                                       ((f:A->num) (x:A) *
                                        (f:A->num) (y':A) ==
                                        1)
                                       ((num_mod:num->num->num->bool)
                                       (r:num))
                                       ==> (y':A) = (y:A)))) [58]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_DELETE]),5,14,13,12,18,20,25,24,23,22,57;
                    (CARD:(A->bool)->num)
                    ((s:A->bool) DELETE (a:A) DELETE (b:A)) =
                    (n:num) - 2 /\
                    (!(x:A).
                         (x:A) IN (s:A->bool) DELETE (a:A) DELETE (b:A)
                         ==> (?(y:A).
                                  ((y:A) IN
                                   (s:A->bool) DELETE
                                   (a:A) DELETE
                                   (b:A) /\
                                   ~((y:A) = (x:A)) /\
                                   ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                                    1)
                                   ((num_mod:num->num->num->bool)
                                   (r:num))) /\
                                  (!(y':A).
                                       (y':A) IN
                                       (s:A->bool) DELETE
                                       (a:A) DELETE
                                       (b:A) /\
                                       ~((y':A) = (x:A)) /\
                                       ((f:A->num) (x:A) *
                                        (f:A->num) (y':A) ==
                                        1)
                                       ((num_mod:num->num->num->bool)
                                       (r:num))
                                       ==> (y':A) = (y:A)))) [59]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [FINITE_DELETE; ASSUME (parse_term "FINITE(s:A->bool)"); CARD_DELETE]),5,14,13,12,18,20,25,24,23,22,58;
                    (FINITE:(A->bool)->bool)
                    ((s:A->bool) DELETE (a:A) DELETE (b:A)) /\
                    (CARD:(A->bool)->num)
                    ((s:A->bool) DELETE (a:A) DELETE (b:A)) =
                    (n:num) - 2 /\
                    (!(x:A).
                         (x:A) IN (s:A->bool) DELETE (a:A) DELETE (b:A)
                         ==> (?(y:A).
                                  ((y:A) IN
                                   (s:A->bool) DELETE
                                   (a:A) DELETE
                                   (b:A) /\
                                   ~((y:A) = (x:A)) /\
                                   ((f:A->num) (x:A) * (f:A->num) (y:A) ==
                                    1)
                                   ((num_mod:num->num->num->bool)
                                   (r:num))) /\
                                  (!(y':A).
                                       (y':A) IN
                                       (s:A->bool) DELETE
                                       (a:A) DELETE
                                       (b:A) /\
                                       ~((y':A) = (x:A)) /\
                                       ((f:A->num) (x:A) *
                                        (f:A->num) (y':A) ==
                                        1)
                                       ((num_mod:num->num->num->bool)
                                       (r:num))
                                       ==> (y':A) = (y:A)))) [60]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FINITE_DELETE]),5,14,13,12,18,20,25,24,23,22,59;
                    ((nproduct:(A->bool)->(A->num)->num)
                     ((s:A->bool) DELETE (a:A) DELETE (b:A))
                     (f:A->num) ==
                     1)
                    ((num_mod:num->num->num->bool) (r:num))
                    ==> ((nproduct:(A->bool)->(A->num)->num)
                         (s:A->bool)
                         (f:A->num) ==
                         1)
                        ((num_mod:num->num->num->bool) (r:num)) [61]
                    proof
                      assume ((nproduct:(A->bool)->(A->num)->num)
                              ((s:A->bool) DELETE (a:A) DELETE (b:A))
                              (f:A->num) ==
                              1)
                             ((num_mod:num->num->num->bool) (r:num)) [62];
                      (s:A->bool) =
                      (a:A) INSERT
                      (b:A) INSERT
                      ((s:A->bool) DELETE (a:A) DELETE (b:A)) [63]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),5,14,13,12,18,20,25,24,23,22,62;
                      ((f:A->num) (a:A) * (f:A->num) (b:A) == 1)
                      ((num_mod:num->num->num->bool) (r:num)) /\
                      ((nproduct:(A->bool)->(A->num)->num)
                       ((s:A->bool) DELETE (a:A) DELETE (b:A))
                       (f:A->num) ==
                       1)
                      ((num_mod:num->num->num->bool) (r:num)) [64]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),5,14,13,12,18,20,25,24,23,22,62;
                      (((f:A->num) (a:A) * (f:A->num) (b:A)) *
                       (nproduct:(A->bool)->(A->num)->num)
                       ((s:A->bool) DELETE (a:A) DELETE (b:A))
                       (f:A->num) ==
                       1 * 1)
                      ((num_mod:num->num->num->bool) (r:num)) [65]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_MULT),5,14,13,12,18,20,25,24,23,22,62,64;
                      (((f:A->num) (a:A) * (f:A->num) (b:A)) *
                       (nproduct:(A->bool)->(A->num)->num)
                       ((s:A->bool) DELETE (a:A) DELETE (b:A))
                       (f:A->num) ==
                       1)
                      ((num_mod:num->num->num->bool) (r:num)) [66]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SYM (NUM_REDUCE_CONV (parse_term "1 * 1"))]),5,14,13,12,18,20,25,24,23,22,62,65;
                      ((f:A->num) (a:A) *
                       (f:A->num) (b:A) *
                       (nproduct:(A->bool)->(A->num)->num)
                       ((s:A->bool) DELETE (a:A) DELETE (b:A))
                       (f:A->num) ==
                       1)
                      ((num_mod:num->num->num->bool) (r:num)) [67]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_ASSOC]),5,14,13,12,18,20,25,24,23,22,62,66;
                      ((if (a:A) IN
                           (b:A) INSERT
                           ((s:A->bool) DELETE (a:A) DELETE (b:A))
                        then if (b:A) IN
                                (s:A->bool) DELETE (a:A) DELETE (b:A)
                             then (nproduct:(A->bool)->(A->num)->num)
                                  ((s:A->bool) DELETE
                                   (a:A) DELETE
                                   (b:A))
                                  (f:A->num)
                             else (f:A->num) (b:A) *
                                  (nproduct:(A->bool)->(A->num)->num)
                                  ((s:A->bool) DELETE
                                   (a:A) DELETE
                                   (b:A))
                                  (f:A->num)
                        else (f:A->num) (a:A) *
                             (if (b:A) IN
                                 (s:A->bool) DELETE (a:A) DELETE (b:A)
                              then (nproduct:(A->bool)->(A->num)->num)
                                   ((s:A->bool) DELETE
                                    (a:A) DELETE
                                    (b:A))
                                   (f:A->num)
                              else (f:A->num) (b:A) *
                                   (nproduct:(A->bool)->(A->num)->num)
                                   ((s:A->bool) DELETE
                                    (a:A) DELETE
                                    (b:A))
                                   (f:A->num))) ==
                       1)
                      ((num_mod:num->num->num->bool) (r:num)) [68]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_INSERT; IN_DELETE; MULT_CLAUSES]),5,14,13,12,18,20,25,24,23,22,62,67;
                      ((nproduct:(A->bool)->(A->num)->num)
                       ((a:A) INSERT
                        (b:A) INSERT
                        ((s:A->bool) DELETE (a:A) DELETE (b:A)))
                       (f:A->num) ==
                       1)
                      ((num_mod:num->num->num->bool) (r:num)) [69]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [NPRODUCT_CLAUSES;
  FINITE_INSERT;
  FINITE_DELETE;
  ASSUME (parse_term "FINITE(s:A->bool)")]),5,14,13,12,18,20,25,24,23,22,62,68;
                    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "s = (a:A) INSERT (b INSERT (s DELETE a DELETE b))")
  SUBST1_TAC),5,14,13,12,18,20,25,24,23,22,62,63,69;
                    ((FINITE:(A->bool)->bool)
                     ((s:A->bool) DELETE (a:A) DELETE (b:A)) /\
                     (CARD:(A->bool)->num)
                     ((s:A->bool) DELETE (a:A) DELETE (b:A)) =
                     (n:num) - 2 /\
                     (!(x:A).
                          (x:A) IN
                          (s:A->bool) DELETE (a:A) DELETE (b:A)
                          ==> (?(y:A).
                                   ((y:A) IN
                                    (s:A->bool) DELETE
                                    (a:A) DELETE
                                    (b:A) /\
                                    ~((y:A) = (x:A)) /\
                                    ((f:A->num) (x:A) *
                                     (f:A->num) (y:A) ==
                                     1)
                                    ((num_mod:num->num->num->bool)
                                    (r:num))) /\
                                   (!(y':A).
                                        (y':A) IN
                                        (s:A->bool) DELETE
                                        (a:A) DELETE
                                        (b:A) /\
                                        ~((y':A) = (x:A)) /\
                                        ((f:A->num) (x:A) *
                                         (f:A->num) (y':A) ==
                                         1)
                                        ((num_mod:num->num->num->bool)
                                        (r:num))
                                        ==> (y':A) = (y:A))))
                     ==> ((nproduct:(A->bool)->(A->num)->num)
                          ((s:A->bool) DELETE (a:A) DELETE (b:A))
                          (f:A->num) ==
                          1)
                         ((num_mod:num->num->num->bool) (r:num)))
                    ==> ((nproduct:(A->bool)->(A->num)->num)
                         (s:A->bool)
                         (f:A->num) ==
                         1)
                        ((num_mod:num->num->num->bool) (r:num)) [70]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),5,14,13,12,18,20,25,24,23,22,60,61;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "(s DELETE a) DELETE (b:A)")))),5,14,13,12,18,20,25,24,23,22,70;
                  (?(y:A).
                       ((y:A) IN (s:A->bool) /\
                        ~((y:A) = (a:A)) /\
                        ((f:A->num) (a:A) * (f:A->num) (y:A) == 1)
                        ((num_mod:num->num->num->bool) (r:num))) /\
                       (!(y':A).
                            (y':A) IN (s:A->bool) /\
                            ~((y':A) = (a:A)) /\
                            ((f:A->num) (a:A) * (f:A->num) (y':A) == 1)
                            ((num_mod:num->num->num->bool) (r:num))
                            ==> (y':A) = (y:A)))
                  ==> (!(s:A->bool).
                           (FINITE:(A->bool)->bool) (s:A->bool) /\
                           (CARD:(A->bool)->num) (s:A->bool) =
                           (n:num) - 2 /\
                           (!(x:A).
                                (x:A) IN (s:A->bool)
                                ==> (?(y:A).
                                         ((y:A) IN (s:A->bool) /\
                                          ~((y:A) = (x:A)) /\
                                          ((f:A->num) (x:A) *
                                           (f:A->num) (y:A) ==
                                           1)
                                          ((num_mod:num->num->num->bool)
                                          (r:num))) /\
                                         (!(y':A).
                                              (y':A) IN (s:A->bool) /\
                                              ~((y':A) = (x:A)) /\
                                              ((f:A->num) (x:A) *
                                               (f:A->num) (y':A) ==
                                               1)
                                              ((num_mod:num->num->num->bool)
                                              (r:num))
                                              ==> (y':A) = (y:A))))
                           ==> ((nproduct:(A->bool)->(A->num)->num)
                                (s:A->bool)
                                (f:A->num) ==
                                1)
                               ((num_mod:num->num->num->bool) (r:num)))
                  ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                       (f:A->num) ==
                       1)
                      ((num_mod:num->num->num->bool) (r:num)) [71]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "b:A") STRIP_ASSUME_TAC)),5,14,13,12,18,20,21;
                  (?!(y:A).
                       (y:A) IN (s:A->bool) /\
                       ~((y:A) = (a:A)) /\
                       ((f:A->num) (a:A) * (f:A->num) (y:A) == 1)
                       ((num_mod:num->num->num->bool) (r:num)))
                  ==> (!(s:A->bool).
                           (FINITE:(A->bool)->bool) (s:A->bool) /\
                           (CARD:(A->bool)->num) (s:A->bool) =
                           (n:num) - 2 /\
                           (!(x:A).
                                (x:A) IN (s:A->bool)
                                ==> (?!(y:A).
                                         (y:A) IN (s:A->bool) /\
                                         ~((y:A) = (x:A)) /\
                                         ((f:A->num) (x:A) *
                                          (f:A->num) (y:A) ==
                                          1)
                                         ((num_mod:num->num->num->bool)
                                         (r:num))))
                           ==> ((nproduct:(A->bool)->(A->num)->num)
                                (s:A->bool)
                                (f:A->num) ==
                                1)
                               ((num_mod:num->num->num->bool) (r:num)))
                  ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                       (f:A->num) ==
                       1)
                      ((num_mod:num->num->num->bool) (r:num)) [72]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_UNIQUE]),5,14,13,12,18,20,71;
                  ((a:A) IN (s:A->bool)
                   ==> (?!(y:A).
                            (y:A) IN (s:A->bool) /\
                            ~((y:A) = (a:A)) /\
                            ((f:A->num) (a:A) * (f:A->num) (y:A) == 1)
                            ((num_mod:num->num->num->bool) (r:num))))
                  ==> (!(s:A->bool).
                           (FINITE:(A->bool)->bool) (s:A->bool) /\
                           (CARD:(A->bool)->num) (s:A->bool) =
                           (n:num) - 2 /\
                           (!(x:A).
                                (x:A) IN (s:A->bool)
                                ==> (?!(y:A).
                                         (y:A) IN (s:A->bool) /\
                                         ~((y:A) = (x:A)) /\
                                         ((f:A->num) (x:A) *
                                          (f:A->num) (y:A) ==
                                          1)
                                         ((num_mod:num->num->num->bool)
                                         (r:num))))
                           ==> ((nproduct:(A->bool)->(A->num)->num)
                                (s:A->bool)
                                (f:A->num) ==
                                1)
                               ((num_mod:num->num->num->bool) (r:num)))
                  ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                       (f:A->num) ==
                       1)
                      ((num_mod:num->num->num->bool) (r:num)) [73]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ASSUME (parse_term "(a:A) IN s")]),5,14,13,12,18,20,72;
                  (!(s:A->bool).
                       (FINITE:(A->bool)->bool) (s:A->bool) /\
                       (CARD:(A->bool)->num) (s:A->bool) = (n:num) - 2 /\
                       (!(x:A).
                            (x:A) IN (s:A->bool)
                            ==> (?!(y:A).
                                     (y:A) IN (s:A->bool) /\
                                     ~((y:A) = (x:A)) /\
                                     ((f:A->num) (x:A) *
                                      (f:A->num) (y:A) ==
                                      1)
                                     ((num_mod:num->num->num->bool)
                                     (r:num))))
                       ==> ((nproduct:(A->bool)->(A->num)->num)
                            (s:A->bool)
                            (f:A->num) ==
                            1)
                           ((num_mod:num->num->num->bool) (r:num)))
                  ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                       (f:A->num) ==
                       1)
                      ((num_mod:num->num->num->bool) (r:num)) [74]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (SPEC (parse_term "a:A")))),5,14,13,12,18,20,73;
                  ((n:num) - 2 < (n:num)
                   ==> (!(s:A->bool).
                            (FINITE:(A->bool)->bool) (s:A->bool) /\
                            (CARD:(A->bool)->num) (s:A->bool) =
                            (n:num) - 2 /\
                            (!(x:A).
                                 (x:A) IN (s:A->bool)
                                 ==> (?!(y:A).
                                          (y:A) IN (s:A->bool) /\
                                          ~((y:A) = (x:A)) /\
                                          ((f:A->num) (x:A) *
                                           (f:A->num) (y:A) ==
                                           1)
                                          ((num_mod:num->num->num->bool)
                                          (r:num))))
                            ==> ((nproduct:(A->bool)->(A->num)->num)
                                 (s:A->bool)
                                 (f:A->num) ==
                                 1)
                                ((num_mod:num->num->num->bool) (r:num))))
                  ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                       (f:A->num) ==
                       1)
                      ((num_mod:num->num->num->bool) (r:num)) [75]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "~(n = 0) ==> n - 2 < n")]),5,14,13,12,18,20,74;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (SPEC (parse_term "n - 2")))),5,14,13,12,18,20,75;
                ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                 (f:A->num) ==
                 1)
                ((num_mod:num->num->num->bool) (r:num)) [76] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) (X_CHOOSE_TAC (parse_term "a:A"))
     (GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]))),5,10,14,13,12,18,19;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,10,14,13,12,18,76;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),5,10,14,13,12,15,17;
            (FINITE:(A->bool)->bool) (s:A->bool) /\
            (CARD:(A->bool)->num) (s:A->bool) = (n:num) /\
            (!(x:A).
                 (x:A) IN (s:A->bool)
                 ==> (?!(y:A).
                          (y:A) IN (s:A->bool) /\
                          ~((y:A) = (x:A)) /\
                          ((f:A->num) (x:A) * (f:A->num) (y:A) == 1)
                          ((num_mod:num->num->num->bool) (r:num))))
            ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool)
                 (f:A->num) ==
                 1)
                ((num_mod:num->num->num->bool) (r:num)) [77]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),5,10,11;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [NPRODUCT_CLAUSES; CONG_REFL]),5,10,77;
        qed
          by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "s:A->bool = {}")),5,7,9;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "s:A->bool")),5,6;
    qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),4;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),3;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let NPRODUCT_PAIRUP = Miz3_inline.prove
 (`!f r s. FINITE s /\
           (!x:A. x IN s ==> ?!y. y IN s /\ ~(y = x) /\
                                  (f(x) * f(y) == 1) (mod r))
           ==> (nproduct s f == 1) (mod r)`,
  ("@binding:100/wilson.ml:78:4:NPRODUCT_PAIRUP:0", {miz|!(f:A->num) (r:num) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (?!(y:A).
                  (y:A) IN (s:A->bool) /\
                  ~((y:A) = (x:A)) /\
                  ((f:A->num) (x:A) * (f:A->num) (y:A) == 1)
                  ((num_mod:num->num->num->bool) (r:num))))
    ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) ==
         1)
        ((num_mod:num->num->num->bool) (r:num)) [1]
proof
  !(s:A->bool) (f:A->num) (r:num).
      (!(x:A).
           (x:A) IN (s:A->bool)
           ==> (?!(y:A).
                    (y:A) IN (s:A->bool) /\
                    ~((y:A) = (x:A)) /\
                    ((f:A->num) (x:A) * (f:A->num) (y:A) == 1)
                    ((num_mod:num->num->num->bool) (r:num))))
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> ((nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) ==
           1)
          ((num_mod:num->num->num->bool) (r:num)) [2]
  proof
    let s be A->bool;
    let f be A->num;
    let r be num;
    assume !(x:A).
               (x:A) IN (s:A->bool)
               ==> (?!(y:A).
                        (y:A) IN (s:A->bool) /\
                        ~((y:A) = (x:A)) /\
                        ((f:A->num) (x:A) * (f:A->num) (y:A) == 1)
                        ((num_mod:num->num->num->bool) (r:num))) [3];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [4];
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (CARD:(A->bool)->num) (s:A->bool) =
    (CARD:(A->bool)->num) (s:A->bool) /\
    (!(x:A).
         (x:A) IN (s:A->bool)
         ==> (?!(y:A).
                  (y:A) IN (s:A->bool) /\
                  ~((y:A) = (x:A)) /\
                  ((f:A->num) (x:A) * (f:A->num) (y:A) == 1)
                  ((num_mod:num->num->num->bool) (r:num)))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),4,3;
    ?(n:num).
        (FINITE:(A->bool)->bool) (s:A->bool) /\
        (CARD:(A->bool)->num) (s:A->bool) = (n:num) /\
        (!(x:A).
             (x:A) IN (s:A->bool)
             ==> (?!(y:A).
                      (y:A) IN (s:A->bool) /\
                      ~((y:A) = (x:A)) /\
                      ((f:A->num) (x:A) * (f:A->num) (y:A) == 1)
                      ((num_mod:num->num->num->bool) (r:num)))) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "CARD(s:A->bool)")),4,3,5;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC NPRODUCT_PAIRUP_INDUCT),4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence Wilson's theorem.                                                   *)
(* ------------------------------------------------------------------------- *)

let WILSON = Miz3_inline.prove
 (`!p. prime(p) ==> (FACT(p - 1) == p - 1) (mod p)`,
  ("@binding:100/wilson.ml:90:4:WILSON:0", {miz|!(p:num).
    (prime:num->bool) (p:num)
    ==> ((FACT:num->num) ((p:num) - 1) == (p:num) - 1)
        ((num_mod:num->num->num->bool) (p:num)) [1]
proof
  let p be num;
  (prime:num->bool) (p:num)
  ==> ((FACT:num->num) ((p:num) - 1) == (p:num) - 1)
      ((num_mod:num->num->num->bool) (p:num)) [2]
  proof
    assume (prime:num->bool) (p:num) [3];
    (p:num) = 0
    ==> ((FACT:num->num) ((p:num) - 1) == (p:num) - 1)
        ((num_mod:num->num->num->bool) (p:num)) [4]
    proof
      assume (p:num) = 0 [5];
    qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [PRIME_0]),3,5;
    ~((p:num) = 0)
    ==> ((FACT:num->num) ((p:num) - 1) == (p:num) - 1)
        ((num_mod:num->num->num->bool) (p:num)) [6]
    proof
      assume ~((p:num) = 0) [7];
      (p:num) = 1
      ==> ((FACT:num->num) ((p:num) - 1) == (p:num) - 1)
          ((num_mod:num->num->num->bool) (p:num)) [8]
      proof
        assume (p:num) = 1 [9];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [PRIME_1]),3,7,9;
      ~((p:num) = 1)
      ==> ((FACT:num->num) ((p:num) - 1) == (p:num) - 1)
          ((num_mod:num->num->num->bool) (p:num)) [10]
      proof
        assume ~((p:num) = 1) [11];
        (p:num) = 2
        ==> ((FACT:num->num) ((p:num) - 1) == (p:num) - 1)
            ((num_mod:num->num->num->bool) (p:num)) [12]
        proof
          assume (p:num) = 2 [13];
          (1 == 1) ((num_mod:num->num->num->bool) 2) [14]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [CONG_REFL]),3,7,11,13;
          ((FACT:num->num) (2 - 1) == 2 - 1)
          ((num_mod:num->num->num->bool) 2) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (CONV_TAC NUM_REDUCE_CONV),3,7,11,13,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,11,13,15;
        ~((p:num) = 2)
        ==> ((FACT:num->num) ((p:num) - 1) == (p:num) - 1)
            ((num_mod:num->num->num->bool) (p:num)) [16]
        proof
          assume ~((p:num) = 2) [17];
          (p:num) - 1 = (SUC:num->num) ((p:num) - 2) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),3,7,11,17;
          (FACT:num->num) ((p:num) - 1) =
          (FACT:num->num) ((p:num) - 2) * ((p:num) - 1) [19] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "p - 1 = SUC(p - 2)")
  (fun th -> REWRITE_TAC [th; FACT; MULT_AC])),3,7,11,17,18;
          !(x:num).
              2 <= (x:num) /\ (x:num) <= (p:num) - 2
              ==> (?!(y:num).
                       (2 <= (y:num) /\ (y:num) <= (p:num) - 2) /\
                       ~((y:num) = (x:num)) /\
                       ((x:num) * (y:num) == 1)
                       ((num_mod:num->num->num->bool) (p:num))) [20]
          proof
            let x be num;
            (x:num) <= (p:num) - 2
            ==> 2 <= (x:num)
            ==> (?!(y:num).
                     (2 <= (y:num) /\ (y:num) <= (p:num) - 2) /\
                     ~((y:num) = (x:num)) /\
                     ((x:num) * (y:num) == 1)
                     ((num_mod:num->num->num->bool) (p:num))) [21]
            proof
              assume (x:num) <= (p:num) - 2 [22];
              assume 2 <= (x:num) [23];
              0 < (x:num) /\ (x:num) < (p:num) [24]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),3,7,11,17,23,22;
              !(y:num).
                  0 < (y:num) /\
                  (y:num) < (p:num) /\
                  ((x:num) * (y:num) == 1)
                  ((num_mod:num->num->num->bool) (p:num))
                  ==> (2 <= (y:num) /\ (y:num) <= (p:num) - 2) /\
                      ~((y:num) = (x:num)) /\
                      ((x:num) * (y:num) == 1)
                      ((num_mod:num->num->num->bool) (p:num)) [25]
              proof
                let y be num;
                ((x:num) * (y:num) == 1)
                ((num_mod:num->num->num->bool) (p:num))
                ==> (y:num) < (p:num)
                ==> 0 < (y:num)
                ==> 2 <= (y:num) [26]
                proof
                  assume ((x:num) * (y:num) == 1)
                         ((num_mod:num->num->num->bool) (p:num)) [27];
                  assume (y:num) < (p:num) [28];
                  assume 0 < (y:num) [29];
                  (y:num) = 1 ==> 2 <= (y:num) [30]
                  proof
                    assume (y:num) = 1 [31];
                    2 <= (x:num) ==> ~((x:num) = 1) [32]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),3,7,11,17,22,29,28,31;
                    ~((x:num) = 1) [33]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "2 <= x")),3,7,11,17,23,22,29,28,31,32;
                    ~((x:num) == 1)
                     ((num_mod:num->num->num->bool) (p:num)) [34]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [CONG;
  MOD_LT;
  ARITH_RULE (parse_term "x <= p - 2 /\\ ~(p = 0) ==> x < p");
  ARITH_RULE (parse_term "~(p = 0) /\\ ~(p = 1) ==> 1 < p")]),3,7,11,17,23,22,29,28,31,33;
                    ((x:num) * (y:num) == 1)
                    ((num_mod:num->num->num->bool) (p:num))
                    ==> (F:bool) [35]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES]),3,7,11,17,23,22,29,28,31,34;
                    (F:bool) [36]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(x * y == 1) (mod p)")),3,7,11,17,23,22,29,28,27,31,35;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH_RULE (parse_term "2 <= y <=> 0 < y /\\ ~(y = 1)")]),3,7,11,17,23,22,29,28,27,31,36;
                  ~((y:num) = 1) ==> 2 <= (y:num) [37]
                  proof
                    assume ~((y:num) = 1) [38];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ARITH_RULE (parse_term "2 <= y <=> 0 < y /\\ ~(y = 1)")]),3,7,11,17,23,22,29,28,27,38;
                  2 <= (y:num) [39]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "y = 1")),3,7,11,17,23,22,29,28,27,30,37;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,11,17,23,22,29,28,27,39;
                ((x:num) * (y:num) == 1)
                ((num_mod:num->num->num->bool) (p:num))
                ==> (y:num) < (p:num)
                ==> 0 < (y:num)
                ==> (y:num) <= (p:num) - 2 [40]
                proof
                  assume ((x:num) * (y:num) == 1)
                         ((num_mod:num->num->num->bool) (p:num)) [41];
                  assume (y:num) < (p:num) [42];
                  assume 0 < (y:num) [43];
                  (y:num) = (p:num) - 1 ==> (F:bool) [44]
                  proof
                    assume (y:num) = (p:num) - 1 [45];
                    ((x:num) * ((p:num) - 1) == 1)
                    ((num_mod:num->num->num->bool) (p:num))
                    ==> (F:bool) [46]
                    proof
                      assume ((x:num) * ((p:num) - 1) == 1)
                             ((num_mod:num->num->num->bool) (p:num)) [47];
                      ~((p:num) = 0) ==> (x:num) = 0 \/ 1 <= (p:num) [48]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),3,11,17,23,22,43,42,45,47;
                      (x:num) = 0 \/ 1 <= (p:num) [49]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(p = 0)")),3,7,11,17,23,22,43,42,45,47,48;
                      (x:num) * 1 <= (x:num) * (p:num) [50]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_MULT_LCANCEL]),3,7,11,17,23,22,43,42,45,47,49;
                      (x:num) <= (x:num) * (p:num) [51]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [ARITH_RULE (parse_term "x = x * 1")]),3,7,11,17,23,22,43,42,45,47,50;
                      (x:num) * (p:num) =
                      (x:num) * (p:num) - (x:num) + (x:num) [52]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (GSYM SUB_ADD)),3,7,11,17,23,22,43,42,45,47,51;
                      (x:num) * (p:num) =
                      (x:num) + (x:num) * (p:num) - (x:num) [53]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),3,7,11,17,23,22,43,42,45,47,52;
                      (x:num) * (p:num) =
                      (x:num) + (x:num) * ((p:num) - 1) [54]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_SUB_DISTRIB; MULT_CLAUSES]),3,7,11,17,23,22,43,42,45,47,53;
                      ((x:num) == (x:num))
                      ((num_mod:num->num->num->bool) (p:num)) /\
                      ((x:num) * ((p:num) - 1) == 1)
                      ((num_mod:num->num->num->bool) (p:num)) [55]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [CONG_REFL]),3,7,11,17,23,22,43,42,45,47;
                      ((x:num) + (x:num) * ((p:num) - 1) ==
                       (x:num) + 1)
                      ((num_mod:num->num->num->bool) (p:num)) [56]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_ADD),3,7,11,17,23,22,43,42,45,47,55;
                      ((x:num) + 1 ==
                       (x:num) + (x:num) * ((p:num) - 1))
                      ((num_mod:num->num->num->bool) (p:num)) [57]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [CONG_SYM]),3,7,11,17,23,22,43,42,45,47,56;
                      ((x:num) + 1 == (x:num) * (p:num))
                      ((num_mod:num->num->num->bool) (p:num)) [58]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "x * p = x + x * (p - 1)") SUBST1_TAC),3,7,11,17,23,22,43,42,45,47,54,57;
                      (num_divides:num->num->bool) (p:num)
                      ((x:num) * (p:num)) [59]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [divides; MULT_SYM]),3,7,11,17,23,22,43,42,45,47;
                      ((x:num) * (p:num) == 0)
                      ((num_mod:num->num->num->bool) (p:num)) [60]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONG_0]),3,7,11,17,23,22,43,42,45,47,59;
                      ((x:num) + 1 == (x:num) * (p:num))
                      ((num_mod:num->num->num->bool) (p:num)) /\
                      ((x:num) * (p:num) == 0)
                      ((num_mod:num->num->num->bool) (p:num)) [61]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,7,11,17,23,22,43,42,45,47,58,60;
                      ?(y:num).
                          ((x:num) + 1 == (y:num))
                          ((num_mod:num->num->num->bool) (p:num)) /\
                          ((y:num) == 0)
                          ((num_mod:num->num->num->bool) (p:num)) [62]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "x * p:num")),3,7,11,17,23,22,43,42,45,47,61;
                      ((x:num) + 1 == 0)
                      ((num_mod:num->num->num->bool) (p:num)) [63]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_TRANS),3,7,11,17,23,22,43,42,45,47,62;
                      (x:num) <= (p:num) - 2
                      ==> 2 <= (x:num)
                      ==> (p:num) <= (x:num) + 1 \/ (x:num) + 1 = 0
                      ==> (F:bool) [64]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),3,7,11,17,43,42,45,47;
                      (p:num) <= (x:num) + 1 \/ (x:num) + 1 = 0
                      ==> (F:bool) [65]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC [parse_term "2 <= x"; parse_term "x <= p - 2"]),3,7,11,17,23,22,43,42,45,47,64;
                      ~(num_divides:num->num->bool) (p:num)
                       ((x:num) + 1) [66]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE))),3,7,11,17,23,22,43,42,45,47,65;
                      ((x:num) + 1 == 0)
                      ((num_mod:num->num->num->bool) (p:num))
                      ==> (F:bool) [67]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONG_0]),3,7,11,17,23,22,43,42,45,47,66;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(x + 1 == 0) (mod p)") MP_TAC),3,7,11,17,23,22,43,42,45,47,63,67;
                    ~((x:num) * ((p:num) - 1) == 1)
                     ((num_mod:num->num->num->bool) (p:num)) [68]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,7,11,17,23,22,43,42,45,46;
                    ((x:num) * (y:num) == 1)
                    ((num_mod:num->num->num->bool) (p:num))
                    ==> (F:bool) [69]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,11,17,23,22,43,42,45,68;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "(x * y == 1) (mod p)")),3,7,11,17,23,22,43,42,41,45,69;
                  ~((y:num) = (p:num) - 1) [70]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,7,11,17,23,22,43,42,41,44;
                  (y:num) < (p:num) /\ ~((y:num) = (p:num) - 1) [71]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,11,17,23,22,43,42,41,70;
                  (y:num) <= (p:num) - 2 [72]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE (parse_term "y < p /\\ ~(y = p - 1) ==> y <= p - 2"))),3,7,11,17,23,22,43,42,41,71;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,11,17,23,22,43,42,41,72;
                (y:num) = (x:num)
                ==> ((x:num) * (y:num) == 1)
                    ((num_mod:num->num->num->bool) (p:num))
                ==> (y:num) < (p:num)
                ==> 0 < (y:num)
                ==> (F:bool) [73]
                proof
                  assume (y:num) = (x:num) [74];
                  assume ((x:num) * (y:num) == 1)
                         ((num_mod:num->num->num->bool) (p:num)) [75];
                  assume (y:num) < (p:num) [76];
                  assume 0 < (y:num) [77];
                  ((x:num) * (x:num) == 1)
                  ((num_mod:num->num->num->bool) (p:num))
                  ==> (x:num) < (p:num)
                  ==> 0 < (x:num)
                  ==> (F:bool) [78]
                  proof
                    assume ((x:num) * (x:num) == 1)
                           ((num_mod:num->num->num->bool) (p:num)) [79];
                    assume (x:num) < (p:num) [80];
                    assume 0 < (x:num) [81];
                    2 <= (x:num) ==> (x:num) + 1 = 0 \/ 1 <= (x:num) [82]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),3,7,11,17,22,81,80,79;
                    (x:num) + 1 = 0 \/ 1 <= (x:num) [83]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "2 <= x")),3,7,11,17,23,22,81,80,79,82;
                    ((x:num) + 1) * 1 <= ((x:num) + 1) * (x:num) [84]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_MULT_LCANCEL]),3,7,11,17,23,22,81,80,79,83;
                    1 + ((x:num) + 1) * (x:num) - ((x:num) + 1) * 1 =
                    (x:num) * (x:num) [85]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term
        "(x + 1) * 1 <= (x + 1) * x\n      ==> 1 + (x + 1) * x - (x + 1) * 1 = x * x"))),3,7,11,17,23,22,81,80,79,84;
                    1 + ((x:num) + 1) * ((x:num) - 1) =
                    (x:num) * (x:num) [86]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_SUB_DISTRIB]),3,7,11,17,23,22,81,80,79,85;
                    (1 + ((x:num) + 1) * ((x:num) - 1) == 1 + 0)
                    ((num_mod:num->num->num->bool) (p:num)) [87] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "1 + (x + 1) * (x - 1) = x * x")
  (fun th -> ASM_REWRITE_TAC [th; ARITH])),3,7,11,17,23,22,81,80,79,86;
                    (((x:num) + 1) * ((x:num) - 1) == 0)
                    ((num_mod:num->num->num->bool) (p:num)) [88]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM (SPEC (parse_term "1") CONG_ADD_LCANCEL_EQ)]),3,7,11,17,23,22,81,80,79,87;
                    ~((p:num) = 0)
                    ==> ~((p:num) = 1)
                    ==> (x:num) <= (p:num) - 2
                    ==> 2 <= (x:num)
                    ==> (p:num) <= (x:num) + 1 \/ (x:num) + 1 = 0
                    ==> (F:bool) [89]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),3,17,81,80,79;
                    (p:num) <= (x:num) + 1 \/ (x:num) + 1 = 0
                    ==> (F:bool) [90] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "2 <= x";
  parse_term "x <= p - 2";
  parse_term "~(p = 1)";
  parse_term "~(p = 0)"]),3,7,11,17,23,22,81,80,79,89;
                    ~((p:num) = 0)
                    ==> ~((p:num) = 1)
                    ==> (x:num) <= (p:num) - 2
                    ==> 2 <= (x:num)
                    ==> (p:num) <= (x:num) - 1 \/ (x:num) - 1 = 0
                    ==> (F:bool) [91]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ARITH_TAC),3,17,81,80,79;
                    (p:num) <= (x:num) - 1 \/ (x:num) - 1 = 0
                    ==> (F:bool) [92] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "2 <= x";
  parse_term "x <= p - 2";
  parse_term "~(p = 1)";
  parse_term "~(p = 0)"]),3,7,11,17,23,22,81,80,79,91;
                    (num_divides:num->num->bool) (p:num) ((x:num) + 1) \/
                    (num_divides:num->num->bool) (p:num) ((x:num) - 1)
                    ==> (F:bool) [93]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN ((o) MP_TAC (MATCH_MP DIVIDES_LE)))),3,7,11,17,23,22,81,80,79,90,92;
                    (prime:num->bool) (p:num) /\
                    (num_divides:num->num->bool) (p:num)
                    (((x:num) + 1) * ((x:num) - 1))
                    ==> (F:bool) [94]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP PRIME_DIVPROD))),3,7,11,17,23,22,81,80,79,93;
                    ~(num_divides:num->num->bool) (p:num)
                     (((x:num) + 1) * ((x:num) - 1)) [95]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (CONJ (ASSUME (parse_term "prime p"))))),3,7,11,17,23,22,81,80,79,94;
                    (((x:num) + 1) * ((x:num) - 1) == 0)
                    ((num_mod:num->num->num->bool) (p:num))
                    ==> (F:bool) [96]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONG_0]),3,7,11,17,23,22,81,80,79,95;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "((x + 1) * (x - 1) == 0) (mod p)") MP_TAC),3,7,11,17,23,22,81,80,79,88,96;
                  (F:bool) [97]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),3,7,11,17,23,22,77,76,75,74,78;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,11,17,23,22,77,76,75,74,97;
                ((x:num) * (y:num) == 1)
                ((num_mod:num->num->num->bool) (p:num))
                ==> (y:num) < (p:num)
                ==> 0 < (y:num)
                ==> ((x:num) * (y:num) == 1)
                    ((num_mod:num->num->num->bool) (p:num)) [98]
                proof
                  assume ((x:num) * (y:num) == 1)
                         ((num_mod:num->num->num->bool) (p:num)) [99];
                  assume (y:num) < (p:num) [100];
                  assume 0 < (y:num) [101];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,7,11,17,23,22,101,100,99;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 4 (REPEAT STRIP_TAC),3,7,11,17,23,22,26,40,73,98;
              (?(y:num).
                   0 < (y:num) /\
                   (y:num) < (p:num) /\
                   ((x:num) * (y:num) == 1)
                   ((num_mod:num->num->num->bool) (p:num)))
              ==> (?(y:num).
                       (2 <= (y:num) /\ (y:num) <= (p:num) - 2) /\
                       ~((y:num) = (x:num)) /\
                       ((x:num) * (y:num) == 1)
                       ((num_mod:num->num->num->bool) (p:num))) [102]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),3,7,11,17,23,22,25;
              !(y:num) (x':num).
                  ((0 < (y:num) /\
                    (y:num) < (p:num) /\
                    ((x:num) * (y:num) == 1)
                    ((num_mod:num->num->num->bool) (p:num))) /\
                   0 < (x':num) /\
                   (x':num) < (p:num) /\
                   ((x:num) * (x':num) == 1)
                   ((num_mod:num->num->num->bool) (p:num))
                   ==> (y:num) = (x':num))
                  ==> ((2 <= (y:num) /\ (y:num) <= (p:num) - 2) /\
                       ~((y:num) = (x:num)) /\
                       ((x:num) * (y:num) == 1)
                       ((num_mod:num->num->num->bool) (p:num))) /\
                      (2 <= (x':num) /\ (x':num) <= (p:num) - 2) /\
                      ~((x':num) = (x:num)) /\
                      ((x:num) * (x':num) == 1)
                      ((num_mod:num->num->num->bool) (p:num))
                  ==> (y:num) = (x':num) [103]
              proof
                let y x' be num;
                ((0 < (y:num) /\
                  (y:num) < (p:num) /\
                  ((x:num) * (y:num) == 1)
                  ((num_mod:num->num->num->bool) (p:num))) /\
                 0 < (x':num) /\
                 (x':num) < (p:num) /\
                 ((x:num) * (x':num) == 1)
                 ((num_mod:num->num->num->bool) (p:num))
                 ==> (y:num) = (x':num))
                ==> ((2 <= (y:num) /\ (y:num) <= (p:num) - 2) /\
                     ~((y:num) = (x:num)) /\
                     ((x:num) * (y:num) == 1)
                     ((num_mod:num->num->num->bool) (p:num))) /\
                    (2 <= (x':num) /\ (x':num) <= (p:num) - 2) /\
                    ~((x':num) = (x:num)) /\
                    ((x:num) * (x':num) == 1)
                    ((num_mod:num->num->num->bool) (p:num))
                ==> (y:num) = (x':num) [104]
                proof
                  assume (0 < (y:num) /\
                          (y:num) < (p:num) /\
                          ((x:num) * (y:num) == 1)
                          ((num_mod:num->num->num->bool) (p:num))) /\
                         0 < (x':num) /\
                         (x':num) < (p:num) /\
                         ((x:num) * (x':num) == 1)
                         ((num_mod:num->num->num->bool) (p:num))
                         ==> (y:num) = (x':num) [105];
                  ((x:num) * (x':num) == 1)
                  ((num_mod:num->num->num->bool) (p:num))
                  ==> ~((x':num) = (x:num))
                  ==> (x':num) <= (p:num) - 2
                  ==> 2 <= (x':num)
                  ==> ((x:num) * (y:num) == 1)
                      ((num_mod:num->num->num->bool) (p:num))
                  ==> ~((y:num) = (x:num))
                  ==> (y:num) <= (p:num) - 2
                  ==> 2 <= (y:num)
                  ==> (y:num) = (x':num) [106]
                  proof
                    assume ((x:num) * (x':num) == 1)
                           ((num_mod:num->num->num->bool) (p:num)) [107];
                    assume ~((x':num) = (x:num)) [108];
                    assume (x':num) <= (p:num) - 2 [109];
                    assume 2 <= (x':num) [110];
                    assume ((x:num) * (y:num) == 1)
                           ((num_mod:num->num->num->bool) (p:num)) [111];
                    assume ~((y:num) = (x:num)) [112];
                    assume (y:num) <= (p:num) - 2 [113];
                    assume 2 <= (y:num) [114];
                    (0 < (y:num) /\ (y:num) < (p:num)) /\
                    0 < (x':num) /\
                    (x':num) < (p:num) [115]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),3,7,11,17,23,22,114,113,112,111,110,109,108,107;
                    (0 < (y:num) /\
                     (y:num) < (p:num) /\
                     ((x:num) * (y:num) == 1)
                     ((num_mod:num->num->num->bool) (p:num))) /\
                    0 < (x':num) /\
                    (x':num) < (p:num) /\
                    ((x:num) * (x':num) == 1)
                    ((num_mod:num->num->num->bool) (p:num)) [116]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,11,17,23,22,114,113,112,111,110,109,108,107,115;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),3,7,11,17,23,22,105,114,113,112,111,110,109,108,107,116;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),3,7,11,17,23,22,105,106;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,7,11,17,23,22,104;
              (!(y:num) (x':num).
                   (0 < (y:num) /\
                    (y:num) < (p:num) /\
                    ((x:num) * (y:num) == 1)
                    ((num_mod:num->num->num->bool) (p:num))) /\
                   0 < (x':num) /\
                   (x':num) < (p:num) /\
                   ((x:num) * (x':num) == 1)
                   ((num_mod:num->num->num->bool) (p:num))
                   ==> (y:num) = (x':num))
              ==> (!(y:num) (x':num).
                       ((2 <= (y:num) /\ (y:num) <= (p:num) - 2) /\
                        ~((y:num) = (x:num)) /\
                        ((x:num) * (y:num) == 1)
                        ((num_mod:num->num->num->bool) (p:num))) /\
                       (2 <= (x':num) /\ (x':num) <= (p:num) - 2) /\
                       ~((x':num) = (x:num)) /\
                       ((x:num) * (x':num) == 1)
                       ((num_mod:num->num->num->bool) (p:num))
                       ==> (y:num) = (x':num)) [117]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT (then_ (MATCH_MP_TAC MONO_FORALL) GEN_TAC)),3,7,11,17,23,22,103;
              ((?(y:num).
                    0 < (y:num) /\
                    (y:num) < (p:num) /\
                    ((x:num) * (y:num) == 1)
                    ((num_mod:num->num->num->bool) (p:num)))
               ==> (?(y:num).
                        (2 <= (y:num) /\ (y:num) <= (p:num) - 2) /\
                        ~((y:num) = (x:num)) /\
                        ((x:num) * (y:num) == 1)
                        ((num_mod:num->num->num->bool) (p:num)))) /\
              ((!(y:num) (x':num).
                    (0 < (y:num) /\
                     (y:num) < (p:num) /\
                     ((x:num) * (y:num) == 1)
                     ((num_mod:num->num->num->bool) (p:num))) /\
                    0 < (x':num) /\
                    (x':num) < (p:num) /\
                    ((x:num) * (x':num) == 1)
                    ((num_mod:num->num->num->bool) (p:num))
                    ==> (y:num) = (x':num))
               ==> (!(y:num) (x':num).
                        ((2 <= (y:num) /\ (y:num) <= (p:num) - 2) /\
                         ~((y:num) = (x:num)) /\
                         ((x:num) * (y:num) == 1)
                         ((num_mod:num->num->num->bool) (p:num))) /\
                        (2 <= (x':num) /\ (x':num) <= (p:num) - 2) /\
                        ~((x':num) = (x:num)) /\
                        ((x:num) * (x':num) == 1)
                        ((num_mod:num->num->num->bool) (p:num))
                        ==> (y:num) = (x':num))) [118]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,7,11,17,23,22,102,117;
              (?(y:num).
                   0 < (y:num) /\
                   (y:num) < (p:num) /\
                   ((x:num) * (y:num) == 1)
                   ((num_mod:num->num->num->bool) (p:num))) /\
              (!(y:num) (x':num).
                   (0 < (y:num) /\
                    (y:num) < (p:num) /\
                    ((x:num) * (y:num) == 1)
                    ((num_mod:num->num->num->bool) (p:num))) /\
                   0 < (x':num) /\
                   (x':num) < (p:num) /\
                   ((x:num) * (x':num) == 1)
                   ((num_mod:num->num->num->bool) (p:num))
                   ==> (y:num) = (x':num))
              ==> (?(y:num).
                       (2 <= (y:num) /\ (y:num) <= (p:num) - 2) /\
                       ~((y:num) = (x:num)) /\
                       ((x:num) * (y:num) == 1)
                       ((num_mod:num->num->num->bool) (p:num))) /\
                  (!(y:num) (x':num).
                       ((2 <= (y:num) /\ (y:num) <= (p:num) - 2) /\
                        ~((y:num) = (x:num)) /\
                        ((x:num) * (y:num) == 1)
                        ((num_mod:num->num->num->bool) (p:num))) /\
                       (2 <= (x':num) /\ (x':num) <= (p:num) - 2) /\
                       ~((x':num) = (x:num)) /\
                       ((x:num) * (x':num) == 1)
                       ((num_mod:num->num->num->bool) (p:num))
                       ==> (y:num) = (x':num)) [119]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_AND),3,7,11,17,23,22,118;
              (?!(y:num).
                   0 < (y:num) /\
                   (y:num) < (p:num) /\
                   ((x:num) * (y:num) == 1)
                   ((num_mod:num->num->num->bool) (p:num)))
              ==> (?!(y:num).
                       (2 <= (y:num) /\ (y:num) <= (p:num) - 2) /\
                       ~((y:num) = (x:num)) /\
                       ((x:num) * (y:num) == 1)
                       ((num_mod:num->num->num->bool) (p:num))) [120]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_UNIQUE_THM]),3,7,11,17,23,22,119;
              (0 < (x:num) /\ (x:num) < (p:num)
               ==> (?!(y:num).
                        0 < (y:num) /\
                        (y:num) < (p:num) /\
                        ((x:num) * (y:num) == 1)
                        ((num_mod:num->num->num->bool) (p:num))))
              ==> (?!(y:num).
                       (2 <= (y:num) /\ (y:num) <= (p:num) - 2) /\
                       ~((y:num) = (x:num)) /\
                       ((x:num) * (y:num) == 1)
                       ((num_mod:num->num->num->bool) (p:num))) [121]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),3,7,11,17,23,22,24,120;
              ((prime:num->bool) (p:num) /\
               0 < (x:num) /\
               (x:num) < (p:num)
               ==> (?!(y:num).
                        0 < (y:num) /\
                        (y:num) < (p:num) /\
                        ((x:num) * (y:num) == 1)
                        ((num_mod:num->num->num->bool) (p:num))))
              ==> (?!(y:num).
                       (2 <= (y:num) /\ (y:num) <= (p:num) - 2) /\
                       ~((y:num) = (x:num)) /\
                       ((x:num) * (y:num) == 1)
                       ((num_mod:num->num->num->bool) (p:num))) [122]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,11,17,23,22,121;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "p:num"; parse_term "x:num"] CONG_UNIQUE_INVERSE_PRIME)),3,7,11,17,23,22,122;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),3,7,11,17,21;
          (FINITE:(num->bool)->bool) (2..(p:num) - 2) /\
          (!(x:num).
               (x:num) IN 2..(p:num) - 2
               ==> (?!(y:num).
                        (y:num) IN 2..(p:num) - 2 /\
                        ~((y:num) = (x:num)) /\
                        ((\(i:num). (i:num)) (x:num) *
                         (\(i:num). (i:num)) (y:num) ==
                         1)
                        ((num_mod:num->num->num->bool) (p:num)))) [123]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG])),3,7,11,17,20;
          ((nproduct:(num->bool)->(num->num)->num) (2..(p:num) - 2)
           (\(i:num). (i:num)) ==
           1)
          ((num_mod:num->num->num->bool) (p:num)) [124]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC NPRODUCT_PAIRUP),3,7,11,17,123;
          ((FACT:num->num) ((p:num) - 2) == 1)
          ((num_mod:num->num->num->bool) (p:num)) [125]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FACT_NPRODUCT_ALT]),3,7,11,17,124;
          ((FACT:num->num) ((p:num) - 2) == 1)
          ((num_mod:num->num->num->bool) (p:num)) /\
          ((p:num) - 1 == (p:num) - 1)
          ((num_mod:num->num->num->bool) (p:num)) [126]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [CONG_REFL]),3,7,11,17,125;
          ((FACT:num->num) ((p:num) - 2) * ((p:num) - 1) ==
           1 * ((p:num) - 1))
          ((num_mod:num->num->num->bool) (p:num)) [127]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_MULT),3,7,11,17,126;
          ((FACT:num->num) ((p:num) - 2) * ((p:num) - 1) ==
           (p:num) - 1)
          ((num_mod:num->num->num->bool) (p:num)) [128]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [ARITH_RULE (parse_term "x = 1 * x")]),3,7,11,17,127;
          ((FACT:num->num) ((p:num) - 1) == (p:num) - 1)
          ((num_mod:num->num->num->bool) (p:num)) [129]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FACT(p - 1) = FACT(p - 2) * (p - 1)") SUBST1_TAC),3,7,11,17,19,128;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),3,7,11,17,129;
        ((FACT:num->num) ((p:num) - 1) == (p:num) - 1)
        ((num_mod:num->num->num->bool) (p:num)) [130]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "p = 2")),3,7,11,12,16;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),3,7,11,130;
      ((FACT:num->num) ((p:num) - 1) == (p:num) - 1)
      ((num_mod:num->num->num->bool) (p:num)) [131]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "p = 1")),3,7,8,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),3,7,131;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (ASM_CASES_TAC (parse_term "p = 0")),3,4,6;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* And in fact we have a converse.                                           *)
(* ------------------------------------------------------------------------- *)

let WILSON_EQ = Miz3_inline.prove
 (`!p. ~(p = 1) ==> (prime p <=> (FACT(p - 1) == p - 1) (mod p))`,
  ("@binding:100/wilson.ml:165:4:WILSON_EQ:0", {miz|!(p:num).
    ~((p:num) = 1)
    ==> (prime:num->bool) (p:num) =
        ((FACT:num->num) ((p:num) - 1) == (p:num) - 1)
        ((num_mod:num->num->num->bool) (p:num)) [1]
proof
  !(n:num).
      ~((n:num) = 1)
      ==> (prime:num->bool) (n:num) =
          ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
          ((num_mod:num->num->num->bool) (n:num)) [2]
  proof
    let n be num;
    ~((n:num) = 1)
    ==> (prime:num->bool) (n:num) =
        ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
        ((num_mod:num->num->num->bool) (n:num)) [3]
    proof
      assume ~((n:num) = 1) [4];
      (prime:num->bool) (n:num)
      ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
          ((num_mod:num->num->num->bool) (n:num)) [5]
        by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [WILSON]),4;
      !(p:num).
          (num_divides:num->num->bool) (p:num) (n:num)
          ==> (prime:num->bool) (p:num)
          ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
              ((num_mod:num->num->num->bool) (n:num))
          ==> (prime:num->bool) (n:num) [6]
      proof
        let p be num;
        assume (num_divides:num->num->bool) (p:num) (n:num) [7];
        assume (prime:num->bool) (p:num) [8];
        (n:num) = 0
        ==> (p:num) <= (n:num) \/ (n:num) = 0
        ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
            ((num_mod:num->num->num->bool) (n:num))
        ==> (prime:num->bool) (n:num) [9]
        proof
          assume (n:num) = 0 [10];
          (FACT:num->num) (0 - 1) = 0 - 1 ==> (prime:num->bool) 0 [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC NUM_REDUCE_CONV),8,7,10;
          ((FACT:num->num) (0 - 1) == 0 - 1)
          ((num_mod:num->num->num->bool) 0)
          ==> (prime:num->bool) 0 [12]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [CONG_MOD_0]),8,7,10,11;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,10,12;
        ~((n:num) = 0)
        ==> (p:num) <= (n:num) \/ (n:num) = 0
        ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
            ((num_mod:num->num->num->bool) (n:num))
        ==> (prime:num->bool) (n:num) [13]
        proof
          assume ~((n:num) = 0) [14];
          (n:num) = (p:num)
          ==> (p:num) < (n:num) \/ (p:num) = (n:num)
          ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
              ((num_mod:num->num->num->bool) (n:num))
          ==> (prime:num->bool) (n:num) [15]
          proof
            assume (n:num) = (p:num) [16];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,14,16;
          ~((n:num) = (p:num))
          ==> (p:num) < (n:num) \/ (p:num) = (n:num)
          ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
              ((num_mod:num->num->num->bool) (n:num))
          ==> (prime:num->bool) (n:num) [17]
          proof
            assume ~((n:num) = (p:num)) [18];
            ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
            ((num_mod:num->num->num->bool) (n:num))
            ==> (num_divides:num->num->bool) (p:num)
                ((FACT:num->num) ((n:num) - 1))
            ==> (prime:num->bool) (n:num) [19]
            proof
              assume ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
                     ((num_mod:num->num->num->bool) (n:num)) [20];
              ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
              ((num_mod:num->num->num->bool) (n:num)) /\
              (num_divides:num->num->bool) (p:num) (n:num) [21]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),8,7,14,18,20;
              ?(m:num).
                  ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
                  ((num_mod:num->num->num->bool) (m:num)) /\
                  (num_divides:num->num->bool) (p:num) (m:num) [22]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n:num")),8,7,14,18,20,21;
              ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
              ((num_mod:num->num->num->bool) (p:num)) [23]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_DIVIDES_MODULUS),8,7,14,18,20,22;
              (num_divides:num->num->bool) (p:num)
              ((FACT:num->num) ((n:num) - 1)) =
              (num_divides:num->num->bool) (p:num) ((n:num) - 1) [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CONG_DIVIDES),8,7,14,18,20,23;
              (num_divides:num->num->bool) (p:num) ((n:num) - 1)
              ==> (prime:num->bool) (n:num) [25]
              proof
                assume (num_divides:num->num->bool) (p:num)
                       ((n:num) - 1) [26];
                (num_divides:num->num->bool) (p:num) ((n:num) - 1) /\
                (num_divides:num->num->bool) (p:num) ((n:num) - 1 + 1) [27]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [ARITH_RULE (parse_term "~(n = 0) ==> n - 1 + 1 = n")]),8,7,14,18,20,26;
                ?(a:num).
                    (num_divides:num->num->bool) (p:num) (a:num) /\
                    (num_divides:num->num->bool) (p:num) ((a:num) + 1) [28]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "n - 1")),8,7,14,18,20,26,27;
                (num_divides:num->num->bool) (p:num) 1 [29]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_ADD_REVR),8,7,14,18,20,26,28;
                (p:num) = 1 ==> (prime:num->bool) (n:num) [30]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_1]),8,7,14,18,20,26;
                (num_divides:num->num->bool) (p:num) 1
                ==> (prime:num->bool) (n:num) [31]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DIVIDES_ONE]),8,7,14,18,20,26,30;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p divides 1") MP_TAC),8,7,14,18,20,26,29,31;
            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "p divides FACT(n - 1) <=> p divides (n - 1)")
  SUBST1_TAC),8,7,14,18,20,24,25;
            (num_divides:num->num->bool) (p:num)
            ((FACT:num->num) ((n:num) - 1))
            ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
                ((num_mod:num->num->num->bool) (n:num))
            ==> (prime:num->bool) (n:num) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ DISCH_TAC (MP_TAC th))),8,7,14,18,19;
            (p:num) <= (n:num) - 1
            ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
                ((num_mod:num->num->num->bool) (n:num))
            ==> (prime:num->bool) (n:num) [33]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [GSYM DIVIDES_FACT_PRIME]),8,7,14,18,32;
            (p:num) < (n:num)
            ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
                ((num_mod:num->num->num->bool) (n:num))
            ==> (prime:num->bool) (n:num) [34]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (MATCH_MP (ARITH_RULE (parse_term "x < y ==> x <= y - 1"))))),8,7,14,18,33;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,14,18,34;
          (p:num) < (n:num) \/ (p:num) = (n:num)
          ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
              ((num_mod:num->num->num->bool) (n:num))
          ==> (prime:num->bool) (n:num) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n:num = p")),8,7,14,15,17;
          (p:num) <= (n:num)
          ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
              ((num_mod:num->num->num->bool) (n:num))
          ==> (prime:num->bool) (n:num) [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LE_LT]),8,7,14,35;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),8,7,14,36;
        (p:num) <= (n:num) \/ (n:num) = 0
        ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
            ((num_mod:num->num->num->bool) (n:num))
        ==> (prime:num->bool) (n:num) [37]
          by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),8,7,9,13;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP DIVIDES_LE))),8,7,37;
      (?(p:num).
           (prime:num->bool) (p:num) /\
           (num_divides:num->num->bool) (p:num) (n:num))
      ==> ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
          ((num_mod:num->num->num->bool) (n:num))
      ==> (prime:num->bool) (n:num) [38]
        by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:num") STRIP_ASSUME_TAC)),6;
      ((FACT:num->num) ((n:num) - 1) == (n:num) - 1)
      ((num_mod:num->num->num->bool) (n:num))
      ==> (prime:num->bool) (n:num) [39]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP PRIME_FACTOR))),4,38;
    qed by MIZ3_HOL_BRANCHES [""] 2 (EQ_TAC),4,5,39;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "n:num")),2;
|miz}));;

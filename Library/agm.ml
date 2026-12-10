(* ========================================================================= *)
(* Arithmetic-geometric mean inequality.                                     *)
(* ========================================================================= *)

needs "Library/products.ml";;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Various trivial lemmas.                                                   *)
(* ------------------------------------------------------------------------- *)

let FORALL_2 = Miz3_inline.prove
 (`!P. (!i. 1 <= i /\ i <= 2 ==> P i) <=> P 1 /\ P 2`,
  ("@binding:Library/agm.ml:13:4:FORALL_2:0", {miz|!(P:num->bool).
    (!(i:num). 1 <= (i:num) /\ (i:num) <= 2 ==> (P:num->bool) (i:num)) =
    ((P:num->bool) 1 /\ (P:num->bool) 2) [1] by MESON_TAC [ARITH_RULE (parse_term "1 <= i /\\ i <= 2 <=> i = 1 \\/ i = 2")];
|miz}));;

let NUMSEG_2 = Miz3_inline.prove
 (`1..2 = {1,2}`,
  ("@binding:Library/agm.ml:17:4:NUMSEG_2:0", {miz|1..2 = {1, 2} [1]
proof
  !(x:num).
      (1 <= (x:num) /\ (x:num) <= 2) = ((x:num) = 1 \/ (x:num) = 2) [2]
    by ARITH_TAC;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; IN_INSERT; NOT_IN_EMPTY; IN_NUMSEG]),2;
|miz}));;

let AGM_2 = Miz3_inline.prove
 (`!x y. x * y <= ((x + y) / &2) pow 2`,
  ("@binding:Library/agm.ml:21:4:AGM_2:0", {miz|!(x:real) (y:real).
    (real_le:real->real->bool)
    ((real_mul:real->real->real) (x:real) (y:real))
    ((real_pow:real->num->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real) (x:real) (y:real))
     ((real_of_num:num->real)2))
    2) [1] by REWRITE_TAC
  [REAL_LE_SQUARE;
  REAL_ARITH
    (parse_term "x * y <= ((x + y) / &2) pow 2 <=> &0 <= (x - y) * (x - y)")];
|miz}));;

let SUM_SPLIT_2 = Miz3_inline.prove
 (`sum(1..2*n) f = sum(1..n) f + sum(n+1..2*n) f`,
  ("@binding:Library/agm.ml:26:4:SUM_SPLIT_2:0", {miz|parameter n be num;
parameter f be num->real;
(sum:(num->bool)->(num->real)->real) (1..2 * (n:num)) (f:num->real) =
(real_add:real->real->real)
((sum:(num->bool)->(num->real)->real) (1..(n:num)) (f:num->real))
((sum:(num->bool)->(num->real)->real) ((n:num) + 1..2 * (n:num))
(f:num->real)) [1] by SIMP_TAC [MULT_2; ARITH_RULE (parse_term "1 <= n + 1"); SUM_ADD_SPLIT];
|miz}));;

let PRODUCT_SPLIT_2 = Miz3_inline.prove
 (`product(1..2*n) f = product(1..n) f * product(n+1..2*n) f`,
  ("@binding:Library/agm.ml:30:4:PRODUCT_SPLIT_2:0", {miz|parameter n be num;
parameter f be num->real;
(product:(num->bool)->(num->real)->real) (1..2 * (n:num)) (f:num->real) =
(real_mul:real->real->real)
((product:(num->bool)->(num->real)->real) (1..(n:num)) (f:num->real))
((product:(num->bool)->(num->real)->real) ((n:num) + 1..2 * (n:num))
(f:num->real)) [1] by SIMP_TAC [MULT_2; ARITH_RULE (parse_term "1 <= n + 1"); PRODUCT_ADD_SPLIT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Specialized induction principle.                                          *)
(* ------------------------------------------------------------------------- *)

let CAUCHY_INDUCT = Miz3_inline.prove
 (`!P. P 2 /\ (!n. P n ==> P(2 * n)) /\ (!n. P(n + 1) ==> P n) ==> !n. P n`,
  ("@binding:Library/agm.ml:38:4:CAUCHY_INDUCT:0", {miz|!(P:num->bool).
    (P:num->bool) 2 /\
    (!(n:num). (P:num->bool) (n:num) ==> (P:num->bool) (2 * (n:num))) /\
    (!(n:num). (P:num->bool) ((n:num) + 1) ==> (P:num->bool) (n:num))
    ==> (!(n:num). (P:num->bool) (n:num)) [1]
proof
  let P be num->bool;
  (!(n:num). (P:num->bool) ((n:num) + 1) ==> (P:num->bool) (n:num))
  ==> (!(n:num). (P:num->bool) (n:num) ==> (P:num->bool) (2 * (n:num)))
  ==> (P:num->bool) 2
  ==> (!(n:num). (P:num->bool) (n:num)) [2]
  proof
    assume !(n:num).
               (P:num->bool) ((n:num) + 1) ==> (P:num->bool) (n:num) [3];
    assume !(n:num).
               (P:num->bool) (n:num) ==> (P:num->bool) (2 * (n:num)) [4];
    assume (P:num->bool) 2 [5];
    !(n:num).
        (!(m:num). (m:num) < (n:num) ==> (P:num->bool) (m:num))
        ==> (P:num->bool) (n:num) [6]
    proof
      let n be num;
      (!(m:num). (m:num) < (n:num) ==> (P:num->bool) (m:num))
      ==> (P:num->bool) (n:num) [7]
      proof
        assume !(m:num). (m:num) < (n:num) ==> (P:num->bool) (m:num) [8];
        (P:num->bool) 0 /\ (P:num->bool) 1 [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "1 = 0 + 1 /\\ 2 = 1 + 1")]),5,4,3,8;
        (P:num->bool) 1 ==> (P:num->bool) 0 ==> (P:num->bool) (n:num) [10]
        proof
          assume (P:num->bool) 1 [11];
          assume (P:num->bool) 0 [12];
          (EVEN:num->bool) (n:num) ==> (P:num->bool) (n:num) [13]
          proof
            assume (EVEN:num->bool) (n:num) [14];
            (?(m:num). (n:num) = 2 * (m:num)) ==> (P:num->bool) (n:num) [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "2 * n = 0 \\/ n < 2 * n")]),5,4,3,8,12,11;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [EVEN_EXISTS]))),5,4,3,8,12,11,14,15;
          ~(EVEN:num->bool) (n:num) ==> (P:num->bool) (n:num) [16]
          proof
            assume ~(EVEN:num->bool) (n:num) [17];
            !(m:num).
                (n:num) = (SUC:num->num) (2 * (m:num))
                ==> (P:num->bool) ((SUC:num->num) (2 * (m:num))) [18] by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "SUC(2 * m) = 1 \\/ m + 1 < SUC(2 * m)");
  ARITH_RULE (parse_term "SUC(2 * m) + 1 = 2 * (m + 1)")]),5,4,3,8,12,11;
            (ODD:num->bool) (n:num) ==> (P:num->bool) (n:num) [19]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [ODD_EXISTS; LEFT_IMP_EXISTS_THM]),5,4,3,8,12,11,18;
            (P:num->bool) (n:num) [20]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [NOT_EVEN]))),5,4,3,8,12,11,17,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,8,12,11,17,20;
          (P:num->bool) (n:num) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "EVEN n")),5,4,3,8,12,11,13,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,8,12,11,21;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "P(0) /\\ P(1)") STRIP_ASSUME_TAC),5,4,3,8,9,10;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_TAC),5,4,3,7;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC num_WF),5,4,3,6;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The main result.                                                          *)
(* ------------------------------------------------------------------------- *)

let AGM = Miz3_inline.prove
 (`!n a. 1 <= n /\ (!i. 1 <= i /\ i <= n ==> &0 <= a(i))
         ==> product(1..n) a <= (sum(1..n) a / &n) pow n`,
  ("@binding:Library/agm.ml:57:4:AGM:0", {miz|!(n:num) (a:num->real).
    1 <= (n:num) /\
    (!(i:num).
         1 <= (i:num) /\ (i:num) <= (n:num)
         ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
             ((a:num->real) (i:num)))
    ==> (real_le:real->real->bool)
        ((product:(num->bool)->(num->real)->real) (1..(n:num))
        (a:num->real))
        ((real_pow:real->num->real)
         ((real_div:real->real->real)
          ((sum:(num->bool)->(num->real)->real) (1..(n:num))
          (a:num->real))
         ((real_of_num:num->real)(n:num)))
        (n:num)) [1]
proof
  !(a:num->real).
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((a:num->real) 1) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((a:num->real) 2)
      ==> (real_le:real->real->bool)
          ((real_mul:real->real->real) ((a:num->real) 1)
          ((a:num->real) 2))
          ((real_pow:real->num->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real) ((a:num->real) 1)
            ((a:num->real) 2))
           ((real_of_num:num->real)2))
          2) [2] by REWRITE_TAC [AGM_2];
  !(a:num->real).
      1 <= 2 /\
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((a:num->real) 1) /\
      (real_le:real->real->bool) ((real_of_num:num->real)0)
      ((a:num->real) 2)
      ==> (real_le:real->real->bool)
          ((product:(num->bool)->(num->real)->real) {1, 2}
          (a:num->real))
          ((real_pow:real->num->real)
           ((real_div:real->real->real)
            ((sum:(num->bool)->(num->real)->real) {1, 2} (a:num->real))
           ((real_of_num:num->real)2))
          2) [3] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [SUM_CLAUSES;
  PRODUCT_CLAUSES;
  FINITE_RULES;
  IN_INSERT;
  NOT_IN_EMPTY;
  ARITH;
  REAL_MUL_RID;
  REAL_ADD_RID]),2;
  !(a:num->real).
      1 <= 2 /\
      (!(i:num).
           1 <= (i:num) /\ (i:num) <= 2
           ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
               ((a:num->real) (i:num)))
      ==> (real_le:real->real->bool)
          ((product:(num->bool)->(num->real)->real) (1..2)
          (a:num->real))
          ((real_pow:real->num->real)
           ((real_div:real->real->real)
            ((sum:(num->bool)->(num->real)->real) (1..2) (a:num->real))
           ((real_of_num:num->real)2))
          2) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_2; NUMSEG_2]),3;
  !(n:num).
      (!(a:num->real).
           1 <= (n:num) /\
           (!(i:num).
                1 <= (i:num) /\ (i:num) <= (n:num)
                ==> (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((a:num->real) (i:num)))
           ==> (real_le:real->real->bool)
               ((product:(num->bool)->(num->real)->real) (1..(n:num))
               (a:num->real))
               ((real_pow:real->num->real)
                ((real_div:real->real->real)
                 ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                 (a:num->real))
                ((real_of_num:num->real)(n:num)))
               (n:num)))
      ==> (!(a:num->real).
               1 <= 2 * (n:num) /\
               (!(i:num).
                    1 <= (i:num) /\ (i:num) <= 2 * (n:num)
                    ==> (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((a:num->real) (i:num)))
               ==> (real_le:real->real->bool)
                   ((product:(num->bool)->(num->real)->real)
                    (1..2 * (n:num))
                   (a:num->real))
                   ((real_pow:real->num->real)
                    ((real_div:real->real->real)
                     ((sum:(num->bool)->(num->real)->real)
                      (1..2 * (n:num))
                     (a:num->real))
                    ((real_of_num:num->real)(2 * (n:num))))
                   (2 * (n:num)))) [5]
  proof
    let n be num;
    (!(a:num->real).
         1 <= (n:num) /\
         (!(i:num).
              1 <= (i:num) /\ (i:num) <= (n:num)
              ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((a:num->real) (i:num)))
         ==> (real_le:real->real->bool)
             ((product:(num->bool)->(num->real)->real) (1..(n:num))
             (a:num->real))
             ((real_pow:real->num->real)
              ((real_div:real->real->real)
               ((sum:(num->bool)->(num->real)->real) (1..(n:num))
               (a:num->real))
              ((real_of_num:num->real)(n:num)))
             (n:num)))
    ==> (!(a:num->real).
             1 <= 2 * (n:num) /\
             (!(i:num).
                  1 <= (i:num) /\ (i:num) <= 2 * (n:num)
                  ==> (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((a:num->real) (i:num)))
             ==> (real_le:real->real->bool)
                 ((product:(num->bool)->(num->real)->real)
                  (1..2 * (n:num))
                 (a:num->real))
                 ((real_pow:real->num->real)
                  ((real_div:real->real->real)
                   ((sum:(num->bool)->(num->real)->real)
                    (1..2 * (n:num))
                   (a:num->real))
                  ((real_of_num:num->real)(2 * (n:num))))
                 (2 * (n:num)))) [6]
    proof
      assume !(a:num->real).
                 1 <= (n:num) /\
                 (!(i:num).
                      1 <= (i:num) /\ (i:num) <= (n:num)
                      ==> (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((a:num->real) (i:num)))
                 ==> (real_le:real->real->bool)
                     ((product:(num->bool)->(num->real)->real)
                      (1..(n:num))
                     (a:num->real))
                     ((real_pow:real->num->real)
                      ((real_div:real->real->real)
                       ((sum:(num->bool)->(num->real)->real)
                        (1..(n:num))
                       (a:num->real))
                      ((real_of_num:num->real)(n:num)))
                     (n:num)) [7];
      !(a:num->real).
          1 <= 2 * (n:num) /\
          (!(i:num).
               1 <= (i:num) /\ (i:num) <= 2 * (n:num)
               ==> (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((a:num->real) (i:num)))
          ==> (real_le:real->real->bool)
              ((product:(num->bool)->(num->real)->real)
               (1..2 * (n:num))
              (a:num->real))
              ((real_pow:real->num->real)
               ((real_div:real->real->real)
                ((sum:(num->bool)->(num->real)->real) (1..2 * (n:num))
                (a:num->real))
               ((real_of_num:num->real)(2 * (n:num))))
              (2 * (n:num))) [8]
      proof
        let a be num->real;
        (!(i:num).
             1 <= (i:num) /\ (i:num) <= 2 * (n:num)
             ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                 ((a:num->real) (i:num)))
        ==> 1 <= 2 * (n:num)
        ==> (real_le:real->real->bool)
            ((product:(num->bool)->(num->real)->real) (1..2 * (n:num))
            (a:num->real))
            ((real_pow:real->num->real)
             ((real_div:real->real->real)
              ((sum:(num->bool)->(num->real)->real) (1..2 * (n:num))
              (a:num->real))
             ((real_of_num:num->real)(2 * (n:num))))
            (2 * (n:num))) [9]
        proof
          assume !(i:num).
                     1 <= (i:num) /\ (i:num) <= 2 * (n:num)
                     ==> (real_le:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((a:num->real) (i:num)) [10];
          assume 1 <= 2 * (n:num) [11];
          !(x:num).
              1 <= (x:num) /\ (x:num) <= (n:num)
              ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((a:num->real) (x:num)) [12]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "i <= n ==> i <= 2 * n")]),7,11,10;
          (FINITE:(num->bool)->bool) (1..(n:num)) /\
          (!(x:num).
               (x:num) IN 1..(n:num)
               ==> (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((a:num->real) (x:num))) [13]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG]),7,11,10,12;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((product:(num->bool)->(num->real)->real) (1..(n:num))
          (a:num->real)) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC PRODUCT_POS_LE),7,11,10,13;
          1 <= (n:num) /\
          (!(i:num).
               1 <= (i:num) /\ (i:num) <= (n:num)
               ==> (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((a:num->real) (i:num))) [15] by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "i <= n ==> i <= 2 * n");
  ARITH_RULE (parse_term "1 <= 2 * n ==> 1 <= n")]),11,10;
          (real_le:real->real->bool)
          ((product:(num->bool)->(num->real)->real) (1..(n:num))
          (a:num->real))
          ((real_pow:real->num->real)
           ((real_div:real->real->real)
            ((sum:(num->bool)->(num->real)->real) (1..(n:num))
            (a:num->real))
           ((real_of_num:num->real)(n:num)))
          (n:num)) [16]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),7,11,10,15;
          !(x:num).
              (n:num) + 1 <= (x:num) /\ (x:num) <= 2 * (n:num)
              ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((a:num->real) (x:num)) [17]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "n + 1 <= i ==> 1 <= i")]),7,11,10;
          (FINITE:(num->bool)->bool) ((n:num) + 1..2 * (n:num)) /\
          (!(x:num).
               (x:num) IN (n:num) + 1..2 * (n:num)
               ==> (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((a:num->real) (x:num))) [18]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG]),7,11,10,17;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((product:(num->bool)->(num->real)->real)
           ((n:num) + 1..2 * (n:num))
          (a:num->real)) [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC PRODUCT_POS_LE),7,11,10,18;
          1 <= (n:num) /\
          (!(i:num).
               1 <= (i:num) /\ (i:num) <= (n:num)
               ==> (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((\(i:num). (a:num->real) ((i:num) + (n:num)))
                   (i:num))) [20] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [ARITH_RULE
     (parse_term "1 <= i /\\ i <= n ==> 1 <= i + n /\\ i + n <= 2 * n");
  ARITH_RULE (parse_term "1 <= 2 * n ==> 1 <= n")])),11,10;
          (real_le:real->real->bool)
          ((product:(num->bool)->(num->real)->real) (1..(n:num))
          (\(i:num). (a:num->real) ((i:num) + (n:num))))
          ((real_pow:real->num->real)
           ((real_div:real->real->real)
            ((sum:(num->bool)->(num->real)->real) (1..(n:num))
            (\(i:num). (a:num->real) ((i:num) + (n:num))))
           ((real_of_num:num->real)(n:num)))
          (n:num)) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),7,11,10,20;
          (real_le:real->real->bool)
          ((product:(num->bool)->(num->real)->real)
           (1 + (n:num)..(n:num) + (n:num))
          (a:num->real))
          ((real_pow:real->num->real)
           ((real_div:real->real->real)
            ((sum:(num->bool)->(num->real)->real)
             (1 + (n:num)..(n:num) + (n:num))
            (a:num->real))
           ((real_of_num:num->real)(n:num)))
          (n:num)) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [PRODUCT_OFFSET; SUM_OFFSET]),7,11,10,21;
          (real_le:real->real->bool)
          ((product:(num->bool)->(num->real)->real)
           (1 + (n:num)..2 * (n:num))
          (a:num->real))
          ((real_pow:real->num->real)
           ((real_div:real->real->real)
            ((sum:(num->bool)->(num->real)->real)
             (1 + (n:num)..2 * (n:num))
            (a:num->real))
           ((real_of_num:num->real)(n:num)))
          (n:num)) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [MULT_2]),7,11,10,22;
          (real_le:real->real->bool)
          ((product:(num->bool)->(num->real)->real)
           ((n:num) + 1..2 * (n:num))
          (a:num->real))
          ((real_pow:real->num->real)
           ((real_div:real->real->real)
            ((sum:(num->bool)->(num->real)->real)
             ((n:num) + 1..2 * (n:num))
            (a:num->real))
           ((real_of_num:num->real)(n:num)))
          (n:num)) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [ADD_SYM]),7,11,10,23;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((product:(num->bool)->(num->real)->real) (1..(n:num))
          (a:num->real)) /\
          (real_le:real->real->bool)
          ((product:(num->bool)->(num->real)->real) (1..(n:num))
          (a:num->real))
          ((real_pow:real->num->real)
           ((real_div:real->real->real)
            ((sum:(num->bool)->(num->real)->real) (1..(n:num))
            (a:num->real))
           ((real_of_num:num->real)(n:num)))
          (n:num)) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((product:(num->bool)->(num->real)->real)
           ((n:num) + 1..2 * (n:num))
          (a:num->real)) /\
          (real_le:real->real->bool)
          ((product:(num->bool)->(num->real)->real)
           ((n:num) + 1..2 * (n:num))
          (a:num->real))
          ((real_pow:real->num->real)
           ((real_div:real->real->real)
            ((sum:(num->bool)->(num->real)->real)
             ((n:num) + 1..2 * (n:num))
            (a:num->real))
           ((real_of_num:num->real)(n:num)))
          (n:num)) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 4 (REPEAT CONJ_TAC),7,11,10,14,16,19,24;
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((product:(num->bool)->(num->real)->real) (1..(n:num))
           (a:num->real))
          ((product:(num->bool)->(num->real)->real)
           ((n:num) + 1..2 * (n:num))
          (a:num->real)))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_div:real->real->real)
             ((sum:(num->bool)->(num->real)->real) (1..(n:num))
             (a:num->real))
            ((real_of_num:num->real)(n:num)))
           (n:num))
          ((real_pow:real->num->real)
           ((real_div:real->real->real)
            ((sum:(num->bool)->(num->real)->real)
             ((n:num) + 1..2 * (n:num))
            (a:num->real))
           ((real_of_num:num->real)(n:num)))
          (n:num))) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL2),7,11,10,25;
          !(x:num).
              (x:num) IN 1..(n:num)
              ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((a:num->real) (x:num)) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG]),7,11,10,12;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((sum:(num->bool)->(num->real)->real) (1..(n:num))
          (a:num->real)) [28]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SUM_POS_LE),7,11,10,27;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((sum:(num->bool)->(num->real)->real) (1..(n:num))
          (a:num->real)) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)(n:num)) [29]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_POS]),7,11,10,28;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_div:real->real->real)
           ((sum:(num->bool)->(num->real)->real) (1..(n:num))
           (a:num->real))
          ((real_of_num:num->real)(n:num))) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_DIV),7,11,10,29;
          !(x:num).
              (x:num) IN (n:num) + 1..2 * (n:num)
              ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((a:num->real) (x:num)) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG]),7,11,10,17;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((sum:(num->bool)->(num->real)->real)
           ((n:num) + 1..2 * (n:num))
          (a:num->real)) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SUM_POS_LE),7,11,10,31;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((sum:(num->bool)->(num->real)->real)
           ((n:num) + 1..2 * (n:num))
          (a:num->real)) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)(n:num)) [33]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_POS]),7,11,10,32;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_div:real->real->real)
           ((sum:(num->bool)->(num->real)->real)
            ((n:num) + 1..2 * (n:num))
           (a:num->real))
          ((real_of_num:num->real)(n:num))) [34]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_DIV),7,11,10,33;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_div:real->real->real)
           ((sum:(num->bool)->(num->real)->real) (1..(n:num))
           (a:num->real))
          ((real_of_num:num->real)(n:num))) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_div:real->real->real)
           ((sum:(num->bool)->(num->real)->real)
            ((n:num) + 1..2 * (n:num))
           (a:num->real))
          ((real_of_num:num->real)(n:num))) [35]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),7,11,10,30,34;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real)
           ((real_div:real->real->real)
            ((sum:(num->bool)->(num->real)->real) (1..(n:num))
            (a:num->real))
           ((real_of_num:num->real)(n:num)))
          ((real_div:real->real->real)
           ((sum:(num->bool)->(num->real)->real)
            ((n:num) + 1..2 * (n:num))
           (a:num->real))
          ((real_of_num:num->real)(n:num)))) [36]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_MUL),7,11,10,35;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real)
           ((real_mul:real->real->real)
            ((sum:(num->bool)->(num->real)->real) (1..(n:num))
            (a:num->real))
           ((real_inv:real->real) ((real_of_num:num->real)(n:num))))
          ((real_mul:real->real->real)
           ((sum:(num->bool)->(num->real)->real)
            ((n:num) + 1..2 * (n:num))
           (a:num->real))
          ((real_inv:real->real) ((real_of_num:num->real)(n:num))))) /\
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_mul:real->real->real)
            ((sum:(num->bool)->(num->real)->real) (1..(n:num))
            (a:num->real))
           ((real_inv:real->real) ((real_of_num:num->real)(n:num))))
          ((real_mul:real->real->real)
           ((sum:(num->bool)->(num->real)->real)
            ((n:num) + 1..2 * (n:num))
           (a:num->real))
          ((real_inv:real->real) ((real_of_num:num->real)(n:num)))))
          ((real_pow:real->num->real)
           ((real_mul:real->real->real)
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((sum:(num->bool)->(num->real)->real) (1..(n:num))
              (a:num->real))
             ((real_inv:real->real) ((real_of_num:num->real)(n:num))))
            ((real_mul:real->real->real)
             ((sum:(num->bool)->(num->real)->real)
              ((n:num) + 1..2 * (n:num))
             (a:num->real))
            ((real_inv:real->real) ((real_of_num:num->real)(n:num)))))
           ((real_inv:real->real) ((real_of_num:num->real)2)))
          2) [37]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM real_div; AGM_2]),7,11,10,36;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real)
           ((real_mul:real->real->real)
            ((sum:(num->bool)->(num->real)->real) (1..(n:num))
            (a:num->real))
           ((real_inv:real->real) ((real_of_num:num->real)(n:num))))
          ((real_mul:real->real->real)
           ((sum:(num->bool)->(num->real)->real)
            ((n:num) + 1..2 * (n:num))
           (a:num->real))
          ((real_inv:real->real) ((real_of_num:num->real)(n:num))))) /\
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_mul:real->real->real)
            ((sum:(num->bool)->(num->real)->real) (1..(n:num))
            (a:num->real))
           ((real_inv:real->real) ((real_of_num:num->real)(n:num))))
          ((real_mul:real->real->real)
           ((sum:(num->bool)->(num->real)->real)
            ((n:num) + 1..2 * (n:num))
           (a:num->real))
          ((real_inv:real->real) ((real_of_num:num->real)(n:num)))))
          ((real_pow:real->num->real)
           ((real_mul:real->real->real)
            ((real_add:real->real->real)
             ((sum:(num->bool)->(num->real)->real) (1..(n:num))
             (a:num->real))
            ((sum:(num->bool)->(num->real)->real)
             ((n:num) + 1..2 * (n:num))
            (a:num->real)))
           ((real_mul:real->real->real)
            ((real_inv:real->real) ((real_of_num:num->real)(n:num)))
           ((real_inv:real->real) ((real_of_num:num->real)2))))
          2) [38]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "(x + y) * (a * b) = (x * a + y * a) * b")]),7,11,10,37;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real)
           ((real_div:real->real->real)
            ((sum:(num->bool)->(num->real)->real) (1..(n:num))
            (a:num->real))
           ((real_of_num:num->real)(n:num)))
          ((real_div:real->real->real)
           ((sum:(num->bool)->(num->real)->real)
            ((n:num) + 1..2 * (n:num))
           (a:num->real))
          ((real_of_num:num->real)(n:num)))) /\
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_div:real->real->real)
            ((sum:(num->bool)->(num->real)->real) (1..(n:num))
            (a:num->real))
           ((real_of_num:num->real)(n:num)))
          ((real_div:real->real->real)
           ((sum:(num->bool)->(num->real)->real)
            ((n:num) + 1..2 * (n:num))
           (a:num->real))
          ((real_of_num:num->real)(n:num))))
          ((real_pow:real->num->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real)
             ((sum:(num->bool)->(num->real)->real) (1..(n:num))
             (a:num->real))
            ((sum:(num->bool)->(num->real)->real)
             ((n:num) + 1..2 * (n:num))
            (a:num->real)))
           ((real_mul:real->real->real)
            ((real_of_num:num->real)(n:num))
           ((real_of_num:num->real)2)))
          2) [39]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_INV_MUL]),7,11,10,38;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real)
           ((real_div:real->real->real)
            ((sum:(num->bool)->(num->real)->real) (1..(n:num))
            (a:num->real))
           ((real_of_num:num->real)(n:num)))
          ((real_div:real->real->real)
           ((sum:(num->bool)->(num->real)->real)
            ((n:num) + 1..2 * (n:num))
           (a:num->real))
          ((real_of_num:num->real)(n:num)))) /\
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_div:real->real->real)
            ((sum:(num->bool)->(num->real)->real) (1..(n:num))
            (a:num->real))
           ((real_of_num:num->real)(n:num)))
          ((real_div:real->real->real)
           ((sum:(num->bool)->(num->real)->real)
            ((n:num) + 1..2 * (n:num))
           (a:num->real))
          ((real_of_num:num->real)(n:num))))
          ((real_pow:real->num->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real)
             ((sum:(num->bool)->(num->real)->real) (1..(n:num))
             (a:num->real))
            ((sum:(num->bool)->(num->real)->real)
             ((n:num) + 1..2 * (n:num))
            (a:num->real)))
           ((real_mul:real->real->real) ((real_of_num:num->real)2)
           ((real_of_num:num->real)(n:num))))
          2) [40]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBST1_TAC (REAL_ARITH (parse_term "&2 * &n = &n * &2"))),7,11,10,39;
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_mul:real->real->real)
           ((real_div:real->real->real)
            ((sum:(num->bool)->(num->real)->real) (1..(n:num))
            (a:num->real))
           ((real_of_num:num->real)(n:num)))
          ((real_div:real->real->real)
           ((sum:(num->bool)->(num->real)->real)
            ((n:num) + 1..2 * (n:num))
           (a:num->real))
          ((real_of_num:num->real)(n:num)))) /\
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_div:real->real->real)
            ((sum:(num->bool)->(num->real)->real) (1..(n:num))
            (a:num->real))
           ((real_of_num:num->real)(n:num)))
          ((real_div:real->real->real)
           ((sum:(num->bool)->(num->real)->real)
            ((n:num) + 1..2 * (n:num))
           (a:num->real))
          ((real_of_num:num->real)(n:num))))
          ((real_pow:real->num->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real)
             ((sum:(num->bool)->(num->real)->real) (1..(n:num))
             (a:num->real))
            ((sum:(num->bool)->(num->real)->real)
             ((n:num) + 1..2 * (n:num))
            (a:num->real)))
           ((real_of_num:num->real)(2 * (n:num))))
          2) [41]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_MUL]),7,11,10,40;
          (real_le:real->real->bool)
          ((real_pow:real->num->real)
           ((real_mul:real->real->real)
            ((real_div:real->real->real)
             ((sum:(num->bool)->(num->real)->real) (1..(n:num))
             (a:num->real))
            ((real_of_num:num->real)(n:num)))
           ((real_div:real->real->real)
            ((sum:(num->bool)->(num->real)->real)
             ((n:num) + 1..2 * (n:num))
            (a:num->real))
           ((real_of_num:num->real)(n:num))))
          (n:num))
          ((real_pow:real->num->real)
           ((real_pow:real->num->real)
            ((real_div:real->real->real)
             ((real_add:real->real->real)
              ((sum:(num->bool)->(num->real)->real) (1..(n:num))
              (a:num->real))
             ((sum:(num->bool)->(num->real)->real)
              ((n:num) + 1..2 * (n:num))
             (a:num->real)))
            ((real_of_num:num->real)(2 * (n:num))))
           2)
          (n:num)) [42]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_POW_LE2),7,11,10,41;
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_div:real->real->real)
             ((sum:(num->bool)->(num->real)->real) (1..(n:num))
             (a:num->real))
            ((real_of_num:num->real)(n:num)))
           (n:num))
          ((real_pow:real->num->real)
           ((real_div:real->real->real)
            ((sum:(num->bool)->(num->real)->real)
             ((n:num) + 1..2 * (n:num))
            (a:num->real))
           ((real_of_num:num->real)(n:num)))
          (n:num)))
          ((real_pow:real->num->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real)
             ((sum:(num->bool)->(num->real)->real) (1..(n:num))
             (a:num->real))
            ((sum:(num->bool)->(num->real)->real)
             ((n:num) + 1..2 * (n:num))
            (a:num->real)))
           ((real_of_num:num->real)(2 * (n:num))))
          (2 * (n:num))) [43]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_POW_MUL; GSYM REAL_POW_POW]),7,11,10,42;
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((product:(num->bool)->(num->real)->real) (1..(n:num))
           (a:num->real))
          ((product:(num->bool)->(num->real)->real)
           ((n:num) + 1..2 * (n:num))
          (a:num->real)))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_div:real->real->real)
             ((sum:(num->bool)->(num->real)->real) (1..(n:num))
             (a:num->real))
            ((real_of_num:num->real)(n:num)))
           (n:num))
          ((real_pow:real->num->real)
           ((real_div:real->real->real)
            ((sum:(num->bool)->(num->real)->real)
             ((n:num) + 1..2 * (n:num))
            (a:num->real))
           ((real_of_num:num->real)(n:num)))
          (n:num))) /\
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_div:real->real->real)
             ((sum:(num->bool)->(num->real)->real) (1..(n:num))
             (a:num->real))
            ((real_of_num:num->real)(n:num)))
           (n:num))
          ((real_pow:real->num->real)
           ((real_div:real->real->real)
            ((sum:(num->bool)->(num->real)->real)
             ((n:num) + 1..2 * (n:num))
            (a:num->real))
           ((real_of_num:num->real)(n:num)))
          (n:num)))
          ((real_pow:real->num->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real)
             ((sum:(num->bool)->(num->real)->real) (1..(n:num))
             (a:num->real))
            ((sum:(num->bool)->(num->real)->real)
             ((n:num) + 1..2 * (n:num))
            (a:num->real)))
           ((real_of_num:num->real)(2 * (n:num))))
          (2 * (n:num))) [44]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),7,11,10,26,43;
          ?(y:real).
              (real_le:real->real->bool)
              ((real_mul:real->real->real)
               ((product:(num->bool)->(num->real)->real) (1..(n:num))
               (a:num->real))
              ((product:(num->bool)->(num->real)->real)
               ((n:num) + 1..2 * (n:num))
              (a:num->real)))
              (y:real) /\
              (real_le:real->real->bool) (y:real)
              ((real_pow:real->num->real)
               ((real_div:real->real->real)
                ((real_add:real->real->real)
                 ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                 (a:num->real))
                ((sum:(num->bool)->(num->real)->real)
                 ((n:num) + 1..2 * (n:num))
                (a:num->real)))
               ((real_of_num:num->real)(2 * (n:num))))
              (2 * (n:num))) [45]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC
  (parse_term "(sum(1..n) a / &n) pow n * (sum(n+1..2*n) a / &n) pow n")),7,11,10,44;
          (real_le:real->real->bool)
          ((real_mul:real->real->real)
           ((product:(num->bool)->(num->real)->real) (1..(n:num))
           (a:num->real))
          ((product:(num->bool)->(num->real)->real)
           ((n:num) + 1..2 * (n:num))
          (a:num->real)))
          ((real_pow:real->num->real)
           ((real_div:real->real->real)
            ((real_add:real->real->real)
             ((sum:(num->bool)->(num->real)->real) (1..(n:num))
             (a:num->real))
            ((sum:(num->bool)->(num->real)->real)
             ((n:num) + 1..2 * (n:num))
            (a:num->real)))
           ((real_of_num:num->real)(2 * (n:num))))
          (2 * (n:num))) [46]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_TRANS),7,11,10,45;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUM_SPLIT_2; PRODUCT_SPLIT_2]),7,11,10,46;
      qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),7,9;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "a:num->real")),7,8;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),6;
  !(n:num).
      (!(a:num->real).
           1 <= (n:num) + 1 /\
           (!(i:num).
                1 <= (i:num) /\ (i:num) <= (n:num) + 1
                ==> (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((a:num->real) (i:num)))
           ==> (real_le:real->real->bool)
               ((product:(num->bool)->(num->real)->real)
                (1..(n:num) + 1)
               (a:num->real))
               ((real_pow:real->num->real)
                ((real_div:real->real->real)
                 ((sum:(num->bool)->(num->real)->real) (1..(n:num) + 1)
                 (a:num->real))
                ((real_of_num:num->real)((n:num) + 1)))
               ((n:num) + 1)))
      ==> (!(a:num->real).
               1 <= (n:num) /\
               (!(i:num).
                    1 <= (i:num) /\ (i:num) <= (n:num)
                    ==> (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((a:num->real) (i:num)))
               ==> (real_le:real->real->bool)
                   ((product:(num->bool)->(num->real)->real)
                    (1..(n:num))
                   (a:num->real))
                   ((real_pow:real->num->real)
                    ((real_div:real->real->real)
                     ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                     (a:num->real))
                    ((real_of_num:num->real)(n:num)))
                   (n:num))) [47]
  proof
    let n be num;
    (!(a:num->real).
         1 <= (n:num) + 1 /\
         (!(i:num).
              1 <= (i:num) /\ (i:num) <= (n:num) + 1
              ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                  ((a:num->real) (i:num)))
         ==> (real_le:real->real->bool)
             ((product:(num->bool)->(num->real)->real) (1..(n:num) + 1)
             (a:num->real))
             ((real_pow:real->num->real)
              ((real_div:real->real->real)
               ((sum:(num->bool)->(num->real)->real) (1..(n:num) + 1)
               (a:num->real))
              ((real_of_num:num->real)((n:num) + 1)))
             ((n:num) + 1)))
    ==> (!(a:num->real).
             1 <= (n:num) /\
             (!(i:num).
                  1 <= (i:num) /\ (i:num) <= (n:num)
                  ==> (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      ((a:num->real) (i:num)))
             ==> (real_le:real->real->bool)
                 ((product:(num->bool)->(num->real)->real) (1..(n:num))
                 (a:num->real))
                 ((real_pow:real->num->real)
                  ((real_div:real->real->real)
                   ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                   (a:num->real))
                  ((real_of_num:num->real)(n:num)))
                 (n:num))) [48]
    proof
      assume !(a:num->real).
                 1 <= (n:num) + 1 /\
                 (!(i:num).
                      1 <= (i:num) /\ (i:num) <= (n:num) + 1
                      ==> (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((a:num->real) (i:num)))
                 ==> (real_le:real->real->bool)
                     ((product:(num->bool)->(num->real)->real)
                      (1..(n:num) + 1)
                     (a:num->real))
                     ((real_pow:real->num->real)
                      ((real_div:real->real->real)
                       ((sum:(num->bool)->(num->real)->real)
                        (1..(n:num) + 1)
                       (a:num->real))
                      ((real_of_num:num->real)((n:num) + 1)))
                     ((n:num) + 1)) [49];
      !(a:num->real).
          1 <= (n:num) /\
          (!(i:num).
               1 <= (i:num) /\ (i:num) <= (n:num)
               ==> (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((a:num->real) (i:num)))
          ==> (real_le:real->real->bool)
              ((product:(num->bool)->(num->real)->real) (1..(n:num))
              (a:num->real))
              ((real_pow:real->num->real)
               ((real_div:real->real->real)
                ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                (a:num->real))
               ((real_of_num:num->real)(n:num)))
              (n:num)) [50]
      proof
        let a be num->real;
        (!(i:num).
             1 <= (i:num) /\ (i:num) <= (n:num)
             ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                 ((a:num->real) (i:num)))
        ==> 1 <= (n:num)
        ==> (real_le:real->real->bool)
            ((product:(num->bool)->(num->real)->real) (1..(n:num))
            (a:num->real))
            ((real_pow:real->num->real)
             ((real_div:real->real->real)
              ((sum:(num->bool)->(num->real)->real) (1..(n:num))
              (a:num->real))
             ((real_of_num:num->real)(n:num)))
            (n:num)) [51]
        proof
          assume !(i:num).
                     1 <= (i:num) /\ (i:num) <= (n:num)
                     ==> (real_le:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((a:num->real) (i:num)) [52];
          assume 1 <= (n:num) [53];
          !(i:num).
              (i:num) <= (n:num) + 1
              ==> 1 <= (i:num)
              ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                  (if (i:num) <= (n:num)
                   then (a:num->real) (i:num)
                   else (real_div:real->real->real)
                        ((sum:(num->bool)->(num->real)->real)
                         (1..(n:num))
                        (a:num->real))
                        ((real_of_num:num->real)(n:num))) [54]
          proof
            let i be num;
            assume (i:num) <= (n:num) + 1 [55];
            assume 1 <= (i:num) [56];
            (i:num) <= (n:num)
            ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((a:num->real) (i:num)) [57]
            proof
              assume (i:num) <= (n:num) [58];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC []),53,52,56,55,58;
            ~((i:num) <= (n:num))
            ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_div:real->real->real)
                 ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                 (a:num->real))
                ((real_of_num:num->real)(n:num))) [59]
            proof
              assume ~((i:num) <= (n:num)) [60];
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((sum:(num->bool)->(num->real)->real) (1..(n:num))
              (a:num->real)) [61]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [SUM_POS_LE; FINITE_NUMSEG; IN_NUMSEG]),53,52,56,55,60;
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((sum:(num->bool)->(num->real)->real) (1..(n:num))
              (a:num->real)) /\
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_of_num:num->real)(n:num)) [62]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POS]),53,52,56,55,60,61;
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_div:real->real->real)
               ((sum:(num->bool)->(num->real)->real) (1..(n:num))
               (a:num->real))
              ((real_of_num:num->real)(n:num))) [63]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_DIV),53,52,56,55,60,62;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),53,52,56,55,60,63;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (COND_CASES_TAC),53,52,56,55,57,59;
          !(i:num).
              1 <= (i:num) /\ (i:num) <= (n:num) + 1
              ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                  (if (i:num) <= (n:num)
                   then (a:num->real) (i:num)
                   else (real_div:real->real->real)
                        ((sum:(num->bool)->(num->real)->real)
                         (1..(n:num))
                        (a:num->real))
                        ((real_of_num:num->real)(n:num))) [64]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),53,52,54;
          !(A:real).
              (real_div:real->real->real)
              ((sum:(num->bool)->(num->real)->real) (1..(n:num))
              (a:num->real))
              ((real_of_num:num->real)(n:num)) =
              (A:real)
              ==> (real_le:real->real->bool)
                  ((product:(num->bool)->(num->real)->real)
                   (1..(n:num) + 1)
                  (\(i:num).
                       if (i:num) <= (n:num)
                       then (a:num->real) (i:num)
                       else (A:real)))
                  ((real_pow:real->num->real)
                   ((real_div:real->real->real)
                    ((sum:(num->bool)->(num->real)->real)
                     (1..(n:num) + 1)
                    (\(i:num).
                         if (i:num) <= (n:num)
                         then (a:num->real) (i:num)
                         else (A:real)))
                   ((real_of_num:num->real)((n:num) + 1)))
                  ((n:num) + 1))
              ==> (real_le:real->real->bool)
                  ((product:(num->bool)->(num->real)->real)
                   (1..(n:num))
                  (a:num->real))
                  ((real_pow:real->num->real) (A:real) (n:num)) [65]
          proof
            let A be real;
            assume (real_div:real->real->real)
                   ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                   (a:num->real))
                   ((real_of_num:num->real)(n:num)) =
                   (A:real) [66];
            (real_lt:real->real->bool) ((real_of_num:num->real)0)
            (A:real)
            ==> (real_le:real->real->bool)
                ((real_mul:real->real->real) (A:real)
                ((product:(num->bool)->(num->real)->real) (1..(n:num))
                (a:num->real)))
                ((real_mul:real->real->real) (A:real)
                ((real_pow:real->num->real) (A:real) (n:num)))
            ==> (real_le:real->real->bool)
                ((product:(num->bool)->(num->real)->real) (1..(n:num))
                (a:num->real))
                ((real_pow:real->num->real) (A:real) (n:num)) [67]
            proof
              assume (real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     (A:real) [68];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [REAL_LE_LMUL_EQ]),53,52,66,68;
            ~(real_lt:real->real->bool) ((real_of_num:num->real)0)
             (A:real)
            ==> (real_le:real->real->bool)
                ((real_mul:real->real->real) (A:real)
                ((product:(num->bool)->(num->real)->real) (1..(n:num))
                (a:num->real)))
                ((real_mul:real->real->real) (A:real)
                ((real_pow:real->num->real) (A:real) (n:num)))
            ==> (real_le:real->real->bool)
                ((product:(num->bool)->(num->real)->real) (1..(n:num))
                (a:num->real))
                ((real_pow:real->num->real) (A:real) (n:num)) [69]
            proof
              assume ~(real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (A:real) [70];
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((sum:(num->bool)->(num->real)->real) (1..(n:num))
              (a:num->real)) [71]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [SUM_POS_LE; FINITE_NUMSEG; IN_NUMSEG]),53,52,66,70;
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((sum:(num->bool)->(num->real)->real) (1..(n:num))
              (a:num->real)) /\
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_of_num:num->real)(n:num)) [72]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POS]),53,52,66,70,71;
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              ((real_div:real->real->real)
               ((sum:(num->bool)->(num->real)->real) (1..(n:num))
               (a:num->real))
              ((real_of_num:num->real)(n:num))) [73]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_LE_DIV),53,52,66,70,72;
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              (A:real) [74]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXPAND_TAC "A"),53,52,66,70,73;
              ~(real_lt:real->real->bool) (A:real)
               ((real_of_num:num->real)0) [75]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_NOT_LT]),53,52,66,70,74;
              (A:real) = (real_of_num:num->real)0 [76]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM REAL_LE_ANTISYM; GSYM REAL_NOT_LT]),53,52,66,70,75;
              (sum:(num->bool)->(num->real)->real) (1..(n:num))
              (a:num->real) =
              (real_of_num:num->real)0
              ==> (real_le:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)0)
                   ((real_inv:real->real)
                   ((real_of_num:num->real)(n:num))))
                  ((product:(num->bool)->(num->real)->real)
                   (1..(n:num))
                  (a:num->real)))
                  ((real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)0)
                   ((real_inv:real->real)
                   ((real_of_num:num->real)(n:num))))
                  ((real_pow:real->num->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)0)
                   ((real_inv:real->real)
                   ((real_of_num:num->real)(n:num))))
                  (n:num)))
              ==> (real_le:real->real->bool)
                  ((product:(num->bool)->(num->real)->real)
                   (1..(n:num))
                  (a:num->real))
                  ((real_pow:real->num->real)
                   ((real_mul:real->real->real)
                    ((real_of_num:num->real)0)
                   ((real_inv:real->real)
                   ((real_of_num:num->real)(n:num))))
                  (n:num)) [77]
              proof
                assume (sum:(num->bool)->(num->real)->real)
                       (1..(n:num))
                       (a:num->real) =
                       (real_of_num:num->real)0 [78];
                (a:num->real) (n:num) = (real_of_num:num->real)0
                ==> (real_le:real->real->bool)
                    ((product:(num->bool)->(num->real)->real)
                     (1..(n:num))
                    (a:num->real))
                    ((real_pow:real->num->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)0)
                     ((real_inv:real->real)
                     ((real_of_num:num->real)(n:num))))
                    (n:num)) [79]
                proof
                  assume (a:num->real) (n:num) =
                         (real_of_num:num->real)0 [80];
                  !(d:num).
                      (a:num->real) ((SUC:num->num) (d:num)) =
                      (real_of_num:num->real)0
                      ==> (sum:(num->bool)->(num->real)->real)
                          (1..(SUC:num->num) (d:num))
                          (a:num->real) =
                          (real_of_num:num->real)0
                      ==> ~(real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           (A:real)
                      ==> (real_div:real->real->real)
                          ((sum:(num->bool)->(num->real)->real)
                           (1..(SUC:num->num) (d:num))
                          (a:num->real))
                          ((real_of_num:num->real)((SUC:num->num)
                                                  (d:num))) =
                          (A:real)
                      ==> (!(i:num).
                               1 <= (i:num) /\
                               (i:num) <= (SUC:num->num) (d:num)
                               ==> (real_le:real->real->bool)
                                   ((real_of_num:num->real)0)
                                   ((a:num->real) (i:num)))
                      ==> (real_le:real->real->bool)
                          ((product:(num->bool)->(num->real)->real)
                           (1..(SUC:num->num) (d:num))
                          (a:num->real))
                          ((real_pow:real->num->real)
                           ((real_mul:real->real->real)
                            ((real_of_num:num->real)0)
                           ((real_inv:real->real)
                           ((real_of_num:num->real)((SUC:num->num)
                                                   (d:num)))))
                          ((SUC:num->num) (d:num))) [81]
                  proof
                    let d be num;
                    assume (a:num->real) ((SUC:num->num) (d:num)) =
                           (real_of_num:num->real)0 [82];
                    assume (sum:(num->bool)->(num->real)->real)
                           (1..(SUC:num->num) (d:num))
                           (a:num->real) =
                           (real_of_num:num->real)0 [83];
                    assume ~(real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            (A:real) [84];
                    assume (real_div:real->real->real)
                           ((sum:(num->bool)->(num->real)->real)
                            (1..(SUC:num->num) (d:num))
                           (a:num->real))
                           ((real_of_num:num->real)((SUC:num->num)
                                                   (d:num))) =
                           (A:real) [85];
                    assume !(i:num).
                               1 <= (i:num) /\
                               (i:num) <= (SUC:num->num) (d:num)
                               ==> (real_le:real->real->bool)
                                   ((real_of_num:num->real)0)
                                   ((a:num->real) (i:num)) [86];
                    (real_le:real->real->bool)
                    (if 1 <= (SUC:num->num) (d:num)
                     then (real_mul:real->real->real)
                          ((product:(num->bool)->(num->real)->real)
                           (1..(d:num))
                          (a:num->real))
                          ((real_of_num:num->real)0)
                     else (product:(num->bool)->(num->real)->real)
                          (1..(d:num))
                          (a:num->real))
                    ((real_of_num:num->real)0) [87]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC
  [ARITH_RULE (parse_term "1 <= SUC n"); REAL_MUL_RZERO; REAL_LE_REFL]),86,85,84,83,82;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [real_pow; REAL_MUL_LZERO; PRODUCT_CLAUSES_NUMSEG]),86,85,84,83,82,87;
                  (?(d:num). (n:num) = (SUC:num->num) (d:num))
                  ==> (real_le:real->real->bool)
                      ((product:(num->bool)->(num->real)->real)
                       (1..(n:num))
                      (a:num->real))
                      ((real_pow:real->num->real)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)0)
                       ((real_inv:real->real)
                       ((real_of_num:num->real)(n:num))))
                      (n:num)) [88]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (CHOOSE_THEN SUBST_ALL_TAC)),52,66,70,78,80,81;
                  (?(d:num). (n:num) = 1 + (d:num))
                  ==> (real_le:real->real->bool)
                      ((product:(num->bool)->(num->real)->real)
                       (1..(n:num))
                      (a:num->real))
                      ((real_pow:real->num->real)
                       ((real_mul:real->real->real)
                        ((real_of_num:num->real)0)
                       ((real_inv:real->real)
                       ((real_of_num:num->real)(n:num))))
                      (n:num)) [89]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "1 + n = SUC n")]),52,66,70,78,80,88;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [LE_EXISTS]))),53,52,66,70,78,80,89;
                (1 <= (n:num) /\ (n:num) <= (n:num)
                 ==> (a:num->real) (n:num) = (real_of_num:num->real)0)
                ==> (real_le:real->real->bool)
                    ((product:(num->bool)->(num->real)->real)
                     (1..(n:num))
                    (a:num->real))
                    ((real_pow:real->num->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)0)
                     ((real_inv:real->real)
                     ((real_of_num:num->real)(n:num))))
                    (n:num)) [90]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LE_REFL]),53,52,66,70,78,79;
                (!(p:num).
                     1 <= (p:num) /\ (p:num) <= (n:num)
                     ==> (a:num->real) (p:num) =
                         (real_of_num:num->real)0)
                ==> (real_le:real->real->bool)
                    ((product:(num->bool)->(num->real)->real)
                     (1..(n:num))
                    (a:num->real))
                    ((real_pow:real->num->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)0)
                     ((real_inv:real->real)
                     ((real_of_num:num->real)(n:num))))
                    (n:num)) [91]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "n:num")))),53,52,66,70,78,90;
                ((!(p:num).
                      1 <= (p:num) /\ (p:num) <= (n:num)
                      ==> (real_le:real->real->bool)
                          ((real_of_num:num->real)0)
                          ((a:num->real) (p:num))) /\
                 (sum:(num->bool)->(num->real)->real) (1..(n:num))
                 (a:num->real) =
                 (real_of_num:num->real)0
                 ==> (!(p:num).
                          1 <= (p:num) /\ (p:num) <= (n:num)
                          ==> (a:num->real) (p:num) =
                              (real_of_num:num->real)0))
                ==> (real_le:real->real->bool)
                    ((product:(num->bool)->(num->real)->real)
                     (1..(n:num))
                    (a:num->real))
                    ((real_pow:real->num->real)
                     ((real_mul:real->real->real)
                      ((real_of_num:num->real)0)
                     ((real_inv:real->real)
                     ((real_of_num:num->real)(n:num))))
                    (n:num)) [92]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC []),53,52,66,70,78,91;
                (real_le:real->real->bool)
                ((product:(num->bool)->(num->real)->real) (1..(n:num))
                (a:num->real))
                ((real_pow:real->num->real)
                 ((real_mul:real->real->real)
                  ((real_of_num:num->real)0)
                 ((real_inv:real->real)
                 ((real_of_num:num->real)(n:num))))
                (n:num)) [93] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "a:num->real"; parse_term "1"; parse_term "n:num"]
     SUM_POS_EQ_0_NUMSEG)),53,52,66,70,78,92;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),53,52,66,70,78,93;
              (sum:(num->bool)->(num->real)->real) (1..(n:num))
              (a:num->real) =
              (real_of_num:num->real)0 \/
              (n:num) = 0
              ==> (real_le:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                    (a:num->real))
                   ((real_inv:real->real)
                   ((real_of_num:num->real)(n:num))))
                  ((product:(num->bool)->(num->real)->real)
                   (1..(n:num))
                  (a:num->real)))
                  ((real_mul:real->real->real)
                   ((real_mul:real->real->real)
                    ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                    (a:num->real))
                   ((real_inv:real->real)
                   ((real_of_num:num->real)(n:num))))
                  ((real_pow:real->num->real)
                   ((real_mul:real->real->real)
                    ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                    (a:num->real))
                   ((real_inv:real->real)
                   ((real_of_num:num->real)(n:num))))
                  (n:num)))
              ==> (real_le:real->real->bool)
                  ((product:(num->bool)->(num->real)->real)
                   (1..(n:num))
                  (a:num->real))
                  ((real_pow:real->num->real)
                   ((real_mul:real->real->real)
                    ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                    (a:num->real))
                   ((real_inv:real->real)
                   ((real_of_num:num->real)(n:num))))
                  (n:num)) [94]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "1 <= n ==> ~(n = 0)")]),53,52,66,70,77;
              (real_div:real->real->real)
              ((sum:(num->bool)->(num->real)->real) (1..(n:num))
              (a:num->real))
              ((real_of_num:num->real)(n:num)) =
              (real_of_num:num->real)0
              ==> (real_le:real->real->bool)
                  ((real_mul:real->real->real)
                   ((real_div:real->real->real)
                    ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                    (a:num->real))
                   ((real_of_num:num->real)(n:num)))
                  ((product:(num->bool)->(num->real)->real)
                   (1..(n:num))
                  (a:num->real)))
                  ((real_mul:real->real->real)
                   ((real_div:real->real->real)
                    ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                    (a:num->real))
                   ((real_of_num:num->real)(n:num)))
                  ((real_pow:real->num->real)
                   ((real_div:real->real->real)
                    ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                    (a:num->real))
                   ((real_of_num:num->real)(n:num)))
                  (n:num)))
              ==> (real_le:real->real->bool)
                  ((product:(num->bool)->(num->real)->real)
                   (1..(n:num))
                  (a:num->real))
                  ((real_pow:real->num->real)
                   ((real_div:real->real->real)
                    ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                    (a:num->real))
                   ((real_of_num:num->real)(n:num)))
                  (n:num)) [95]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [real_div; REAL_ENTIRE; REAL_INV_EQ_0; REAL_OF_NUM_EQ]),53,52,66,70,94;
              (A:real) = (real_of_num:num->real)0
              ==> (real_le:real->real->bool)
                  ((real_mul:real->real->real) (A:real)
                  ((product:(num->bool)->(num->real)->real)
                   (1..(n:num))
                  (a:num->real)))
                  ((real_mul:real->real->real) (A:real)
                  ((real_pow:real->num->real) (A:real) (n:num)))
              ==> (real_le:real->real->bool)
                  ((product:(num->bool)->(num->real)->real)
                   (1..(n:num))
                  (a:num->real))
                  ((real_pow:real->num->real) (A:real) (n:num)) [96]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXPAND_TAC "A"),53,52,66,70,95;
              (real_le:real->real->bool)
              ((real_mul:real->real->real) (A:real)
              ((product:(num->bool)->(num->real)->real) (1..(n:num))
              (a:num->real)))
              ((real_mul:real->real->real) (A:real)
              ((real_pow:real->num->real) (A:real) (n:num)))
              ==> (real_le:real->real->bool)
                  ((product:(num->bool)->(num->real)->real)
                   (1..(n:num))
                  (a:num->real))
                  ((real_pow:real->num->real) (A:real) (n:num)) [97]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "A = &0") MP_TAC),53,52,66,70,76,96;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [REAL_LE_LMUL_EQ]),53,52,66,70,97;
            (real_le:real->real->bool)
            ((real_mul:real->real->real) (A:real)
            ((product:(num->bool)->(num->real)->real) (1..(n:num))
            (a:num->real)))
            ((real_mul:real->real->real) (A:real)
            ((real_pow:real->num->real) (A:real) (n:num)))
            ==> (real_le:real->real->bool)
                ((product:(num->bool)->(num->real)->real) (1..(n:num))
                (a:num->real))
                ((real_pow:real->num->real) (A:real) (n:num)) [98]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "&0 < A")),53,52,66,67,69;
            (real_le:real->real->bool)
            ((real_mul:real->real->real)
             ((real_div:real->real->real)
              ((sum:(num->bool)->(num->real)->real) (1..(n:num))
              (a:num->real))
             ((real_of_num:num->real)(n:num)))
            ((product:(num->bool)->(num->real)->real) (1..(n:num))
            (a:num->real)))
            ((real_pow:real->num->real)
             ((real_div:real->real->real)
              ((sum:(num->bool)->(num->real)->real) (1..(n:num))
              (a:num->real))
             ((real_of_num:num->real)(n:num)))
            ((SUC:num->num) (n:num)))
            ==> (real_le:real->real->bool)
                ((product:(num->bool)->(num->real)->real) (1..(n:num))
                (a:num->real))
                ((real_pow:real->num->real)
                 ((real_div:real->real->real)
                  ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                  (a:num->real))
                 ((real_of_num:num->real)(n:num)))
                (n:num)) [99]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [real_pow]),53,52,66,98;
            (real_le:real->real->bool)
            ((real_mul:real->real->real)
             ((product:(num->bool)->(num->real)->real) (1..(n:num))
             (a:num->real))
            ((real_div:real->real->real)
             ((sum:(num->bool)->(num->real)->real) (1..(n:num))
             (a:num->real))
            ((real_of_num:num->real)(n:num))))
            ((real_pow:real->num->real)
             ((real_div:real->real->real)
              ((sum:(num->bool)->(num->real)->real) (1..(n:num))
              (a:num->real))
             ((real_of_num:num->real)(n:num)))
            ((SUC:num->num) (n:num)))
            ==> (real_le:real->real->bool)
                ((product:(num->bool)->(num->real)->real) (1..(n:num))
                (a:num->real))
                ((real_pow:real->num->real)
                 ((real_div:real->real->real)
                  ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                  (a:num->real))
                 ((real_of_num:num->real)(n:num)))
                (n:num)) [100]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [REAL_MUL_SYM]),53,52,66,99;
            (real_le:real->real->bool)
            ((real_mul:real->real->real)
             ((product:(num->bool)->(num->real)->real) (1..(n:num))
             (a:num->real))
            ((real_div:real->real->real)
             ((sum:(num->bool)->(num->real)->real) (1..(n:num))
             (a:num->real))
            ((real_of_num:num->real)(n:num))))
            ((real_pow:real->num->real)
             ((real_div:real->real->real)
              ((real_add:real->real->real)
               ((sum:(num->bool)->(num->real)->real) (1..(n:num))
               (a:num->real))
              ((real_div:real->real->real)
               ((sum:(num->bool)->(num->real)->real) (1..(n:num))
               (a:num->real))
              ((real_of_num:num->real)(n:num))))
             ((real_add:real->real->real)
              ((real_of_num:num->real)(n:num))
             ((real_of_num:num->real)1)))
            ((SUC:num->num) (n:num)))
            ==> (real_le:real->real->bool)
                ((product:(num->bool)->(num->real)->real) (1..(n:num))
                (a:num->real))
                ((real_pow:real->num->real)
                 ((real_div:real->real->real)
                  ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                  (a:num->real))
                 ((real_of_num:num->real)(n:num)))
                (n:num)) [101]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC
  [REAL_OF_NUM_LE;
  ASSUME (parse_term "1 <= n");
  REAL_FIELD (parse_term "&1 <= &n ==> (s + s / &n) / (&n + &1) = s / &n")]),53,52,66,100;
            (real_le:real->real->bool)
            ((real_mul:real->real->real)
             ((product:(num->bool)->(num->real)->real) (1..(n:num))
             (a:num->real))
            (A:real))
            ((real_pow:real->num->real)
             ((real_div:real->real->real)
              ((real_add:real->real->real)
               ((sum:(num->bool)->(num->real)->real) (1..(n:num))
               (a:num->real))
              (A:real))
             ((real_add:real->real->real)
              ((real_of_num:num->real)(n:num))
             ((real_of_num:num->real)1)))
            ((SUC:num->num) (n:num)))
            ==> (real_le:real->real->bool)
                ((product:(num->bool)->(num->real)->real) (1..(n:num))
                (a:num->real))
                ((real_pow:real->num->real) (A:real) (n:num)) [102]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXPAND_TAC "A"),53,52,66,101;
            (real_le:real->real->bool)
            ((real_mul:real->real->real)
             ((product:(num->bool)->(num->real)->real) (1..(n:num))
             (a:num->real))
            (A:real))
            ((real_pow:real->num->real)
             ((real_div:real->real->real)
              ((real_add:real->real->real)
               ((sum:(num->bool)->(num->real)->real) (1..(n:num))
               (a:num->real))
              (A:real))
             ((real_of_num:num->real)((SUC:num->num) (n:num))))
            ((SUC:num->num) (n:num)))
            ==> (real_le:real->real->bool)
                ((product:(num->bool)->(num->real)->real) (1..(n:num))
                (a:num->real))
                ((real_pow:real->num->real) (A:real) (n:num)) [103]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_SUC]),53,52,66,102;
            (real_le:real->real->bool)
            (if 1 <= (SUC:num->num) (n:num)
             then (real_mul:real->real->real)
                  ((product:(num->bool)->(num->real)->real)
                   (1..(n:num))
                  (a:num->real))
                  (if (SUC:num->num) (n:num) <= (n:num)
                   then (a:num->real) ((SUC:num->num) (n:num))
                   else (A:real))
             else (product:(num->bool)->(num->real)->real) (1..(n:num))
                  (a:num->real))
            ((real_pow:real->num->real)
             ((real_div:real->real->real)
              (if 1 <= (SUC:num->num) (n:num)
               then (real_add:real->real->real)
                    ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                    (a:num->real))
                    (if (SUC:num->num) (n:num) <= (n:num)
                     then (a:num->real) ((SUC:num->num) (n:num))
                     else (A:real))
               else (sum:(num->bool)->(num->real)->real) (1..(n:num))
                    (a:num->real))
             ((real_of_num:num->real)((SUC:num->num) (n:num))))
            ((SUC:num->num) (n:num)))
            ==> (real_le:real->real->bool)
                ((product:(num->bool)->(num->real)->real) (1..(n:num))
                (a:num->real))
                ((real_pow:real->num->real) (A:real) (n:num)) [104]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [ARITH_RULE (parse_term "1 <= SUC n /\\ ~(SUC n <= n)")]),53,52,66,103;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [GSYM ADD1; PRODUCT_CLAUSES_NUMSEG; SUM_CLAUSES_NUMSEG]),53,52,66,104;
          (real_le:real->real->bool)
          ((product:(num->bool)->(num->real)->real) (1..(n:num) + 1)
          (\(i:num).
               if (i:num) <= (n:num)
               then (a:num->real) (i:num)
               else (real_div:real->real->real)
                    ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                    (a:num->real))
                    ((real_of_num:num->real)(n:num))))
          ((real_pow:real->num->real)
           ((real_div:real->real->real)
            ((sum:(num->bool)->(num->real)->real) (1..(n:num) + 1)
            (\(i:num).
                 if (i:num) <= (n:num)
                 then (a:num->real) (i:num)
                 else (real_div:real->real->real)
                      ((sum:(num->bool)->(num->real)->real)
                       (1..(n:num))
                      (a:num->real))
                      ((real_of_num:num->real)(n:num))))
           ((real_of_num:num->real)((n:num) + 1)))
          ((n:num) + 1))
          ==> (real_le:real->real->bool)
              ((product:(num->bool)->(num->real)->real) (1..(n:num))
              (a:num->real))
              ((real_pow:real->num->real)
               ((real_div:real->real->real)
                ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                (a:num->real))
               ((real_of_num:num->real)(n:num)))
              (n:num)) [105]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ABBREV_TAC (parse_term "A = sum(1..n) a / &n")),53,52,65;
          ((!(i:num).
                1 <= (i:num) /\ (i:num) <= (n:num) + 1
                ==> (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    (if (i:num) <= (n:num)
                     then (a:num->real) (i:num)
                     else (real_div:real->real->real)
                          ((sum:(num->bool)->(num->real)->real)
                           (1..(n:num))
                          (a:num->real))
                          ((real_of_num:num->real)(n:num))))
           ==> (real_le:real->real->bool)
               ((product:(num->bool)->(num->real)->real)
                (1..(n:num) + 1)
               (\(i:num).
                    if (i:num) <= (n:num)
                    then (a:num->real) (i:num)
                    else (real_div:real->real->real)
                         ((sum:(num->bool)->(num->real)->real)
                          (1..(n:num))
                         (a:num->real))
                         ((real_of_num:num->real)(n:num))))
               ((real_pow:real->num->real)
                ((real_div:real->real->real)
                 ((sum:(num->bool)->(num->real)->real) (1..(n:num) + 1)
                 (\(i:num).
                      if (i:num) <= (n:num)
                      then (a:num->real) (i:num)
                      else (real_div:real->real->real)
                           ((sum:(num->bool)->(num->real)->real)
                            (1..(n:num))
                           (a:num->real))
                           ((real_of_num:num->real)(n:num))))
                ((real_of_num:num->real)((n:num) + 1)))
               ((n:num) + 1)))
          ==> (real_le:real->real->bool)
              ((product:(num->bool)->(num->real)->real) (1..(n:num))
              (a:num->real))
              ((real_pow:real->num->real)
               ((real_div:real->real->real)
                ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                (a:num->real))
               ((real_of_num:num->real)(n:num)))
              (n:num)) [106]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),53,52,64,105;
          (1 <= (n:num) + 1 /\
           (!(i:num).
                1 <= (i:num) /\ (i:num) <= (n:num) + 1
                ==> (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    ((\(i:num).
                          if (i:num) <= (n:num)
                          then (a:num->real) (i:num)
                          else (real_div:real->real->real)
                               ((sum:(num->bool)->(num->real)->real)
                                (1..(n:num))
                               (a:num->real))
                               ((real_of_num:num->real)(n:num)))
                    (i:num)))
           ==> (real_le:real->real->bool)
               ((product:(num->bool)->(num->real)->real)
                (1..(n:num) + 1)
               (\(i:num).
                    if (i:num) <= (n:num)
                    then (a:num->real) (i:num)
                    else (real_div:real->real->real)
                         ((sum:(num->bool)->(num->real)->real)
                          (1..(n:num))
                         (a:num->real))
                         ((real_of_num:num->real)(n:num))))
               ((real_pow:real->num->real)
                ((real_div:real->real->real)
                 ((sum:(num->bool)->(num->real)->real) (1..(n:num) + 1)
                 (\(i:num).
                      if (i:num) <= (n:num)
                      then (a:num->real) (i:num)
                      else (real_div:real->real->real)
                           ((sum:(num->bool)->(num->real)->real)
                            (1..(n:num))
                           (a:num->real))
                           ((real_of_num:num->real)(n:num))))
                ((real_of_num:num->real)((n:num) + 1)))
               ((n:num) + 1)))
          ==> (real_le:real->real->bool)
              ((product:(num->bool)->(num->real)->real) (1..(n:num))
              (a:num->real))
              ((real_pow:real->num->real)
               ((real_div:real->real->real)
                ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                (a:num->real))
               ((real_of_num:num->real)(n:num)))
              (n:num)) [107]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "1 <= n + 1")])),53,52,106;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPEC (parse_term "\\i. if i <= n then a(i) else sum(1..n) a / &n")))),49,53,52,107;
      qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),49,51;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "a:num->real")),49,50;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),48;
  (!(a:num->real).
       1 <= 2 /\
       (!(i:num).
            1 <= (i:num) /\ (i:num) <= 2
            ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((a:num->real) (i:num)))
       ==> (real_le:real->real->bool)
           ((product:(num->bool)->(num->real)->real) (1..2)
           (a:num->real))
           ((real_pow:real->num->real)
            ((real_div:real->real->real)
             ((sum:(num->bool)->(num->real)->real) (1..2)
             (a:num->real))
            ((real_of_num:num->real)2))
           2)) /\
  (!(n:num).
       (!(a:num->real).
            1 <= (n:num) /\
            (!(i:num).
                 1 <= (i:num) /\ (i:num) <= (n:num)
                 ==> (real_le:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((a:num->real) (i:num)))
            ==> (real_le:real->real->bool)
                ((product:(num->bool)->(num->real)->real) (1..(n:num))
                (a:num->real))
                ((real_pow:real->num->real)
                 ((real_div:real->real->real)
                  ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                  (a:num->real))
                 ((real_of_num:num->real)(n:num)))
                (n:num)))
       ==> (!(a:num->real).
                1 <= 2 * (n:num) /\
                (!(i:num).
                     1 <= (i:num) /\ (i:num) <= 2 * (n:num)
                     ==> (real_le:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((a:num->real) (i:num)))
                ==> (real_le:real->real->bool)
                    ((product:(num->bool)->(num->real)->real)
                     (1..2 * (n:num))
                    (a:num->real))
                    ((real_pow:real->num->real)
                     ((real_div:real->real->real)
                      ((sum:(num->bool)->(num->real)->real)
                       (1..2 * (n:num))
                      (a:num->real))
                     ((real_of_num:num->real)(2 * (n:num))))
                    (2 * (n:num))))) /\
  (!(n:num).
       (!(a:num->real).
            1 <= (n:num) + 1 /\
            (!(i:num).
                 1 <= (i:num) /\ (i:num) <= (n:num) + 1
                 ==> (real_le:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((a:num->real) (i:num)))
            ==> (real_le:real->real->bool)
                ((product:(num->bool)->(num->real)->real)
                 (1..(n:num) + 1)
                (a:num->real))
                ((real_pow:real->num->real)
                 ((real_div:real->real->real)
                  ((sum:(num->bool)->(num->real)->real)
                   (1..(n:num) + 1)
                  (a:num->real))
                 ((real_of_num:num->real)((n:num) + 1)))
                ((n:num) + 1)))
       ==> (!(a:num->real).
                1 <= (n:num) /\
                (!(i:num).
                     1 <= (i:num) /\ (i:num) <= (n:num)
                     ==> (real_le:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((a:num->real) (i:num)))
                ==> (real_le:real->real->bool)
                    ((product:(num->bool)->(num->real)->real)
                     (1..(n:num))
                    (a:num->real))
                    ((real_pow:real->num->real)
                     ((real_div:real->real->real)
                      ((sum:(num->bool)->(num->real)->real)
                       (1..(n:num))
                      (a:num->real))
                     ((real_of_num:num->real)(n:num)))
                    (n:num)))) [108]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),4,5,47;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC CAUCHY_INDUCT),108;
|miz}));;

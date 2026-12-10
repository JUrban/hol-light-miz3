(* ========================================================================= *)
(* Divergence of harmonic series.                                            *)
(* ========================================================================= *)

prioritize_real();;

let HARMONIC_DIVERGES = Miz3_inline.prove
 (`~(?s. !e. &0 < e
             ==> ?N. !n. N <= n ==> abs(sum(1..n) (\i. &1 / &i) - s) < e)`,
  ("@binding:100/divharmonic.ml:7:4:HARMONIC_DIVERGES:0", {miz|~(?(s:real).
      !(e:real).
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (e:real)
          ==> (?(N:num).
                   !(n:num).
                       (N:num) <= (n:num)
                       ==> (real_lt:real->real->bool)
                           ((real_abs:real->real)
                           ((real_sub:real->real->real)
                            ((sum:(num->bool)->(num->real)->real)
                             (1..(n:num))
                            (\(i:num).
                                 (real_div:real->real->real)
                                 ((real_of_num:num->real)1)
                                 ((real_of_num:num->real)(i:num))))
                           (s:real)))
                           (e:real))) [1]
proof
  !(s:real).
      (!(e:real).
           (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (e:real)
           ==> (?(N:num).
                    !(n:num).
                        (N:num) <= (n:num)
                        ==> (real_lt:real->real->bool)
                            ((real_abs:real->real)
                            ((real_sub:real->real->real)
                             ((sum:(num->bool)->(num->real)->real)
                              (1..(n:num))
                             (\(i:num).
                                  (real_div:real->real->real)
                                  ((real_of_num:num->real)1)
                                  ((real_of_num:num->real)(i:num))))
                            (s:real)))
                            (e:real)))
      ==> (F:bool) [2]
  proof
    let s be real;
    assume !(e:real).
               (real_lt:real->real->bool) ((real_of_num:num->real)0)
               (e:real)
               ==> (?(N:num).
                        !(n:num).
                            (N:num) <= (n:num)
                            ==> (real_lt:real->real->bool)
                                ((real_abs:real->real)
                                ((real_sub:real->real->real)
                                 ((sum:(num->bool)->(num->real)->real)
                                  (1..(n:num))
                                 (\(i:num).
                                      (real_div:real->real->real)
                                      ((real_of_num:num->real)1)
                                      ((real_of_num:num->real)(i:num))))
                                (s:real)))
                                (e:real)) [3];
    !(N:num).
        (!(n:num).
             (N:num) <= (n:num)
             ==> (real_lt:real->real->bool)
                 ((real_abs:real->real)
                 ((real_sub:real->real->real)
                  ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                  (\(i:num).
                       (real_div:real->real->real)
                       ((real_of_num:num->real)1)
                       ((real_of_num:num->real)(i:num))))
                 (s:real)))
                 ((real_div:real->real->real)
                  ((real_of_num:num->real)1)
                 ((real_of_num:num->real)4)))
        ==> (F:bool) [4]
    proof
      let N be num;
      assume !(n:num).
               (N:num) <= (n:num)
               ==> (real_lt:real->real->bool)
                   ((real_abs:real->real)
                   ((real_sub:real->real->real)
                    ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                    (\(i:num).
                         (real_div:real->real->real)
                         ((real_of_num:num->real)1)
                         ((real_of_num:num->real)(i:num))))
                   (s:real)))
                   ((real_div:real->real->real)
                    ((real_of_num:num->real)1)
                   ((real_of_num:num->real)4)) [5];
      (N:num) <= ((N:num) + 1) + (N:num) + 1 [6] from ARITH_TAC;
      !(n:num).
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)(n:num))
          ==> (real_le:real->real->bool)
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_of_num:num->real)2))
              ((real_mul:real->real->real)
               ((real_add:real->real->real)
                ((real_of_num:num->real)(N:num))
               ((real_of_num:num->real)1))
              ((real_div:real->real->real) ((real_of_num:num->real)1)
              ((real_mul:real->real->real) ((real_of_num:num->real)2)
              ((real_add:real->real->real)
               ((real_of_num:num->real)(N:num))
              ((real_of_num:num->real)1))))) [7]
      proof
        let n be num;
      qed from CONV_TAC REAL_FIELD;
      (real_le:real->real->bool)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))
      ((real_mul:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(N:num))
       ((real_of_num:num->real)1))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_mul:real->real->real) ((real_of_num:num->real)2)
      ((real_add:real->real->real) ((real_of_num:num->real)(N:num))
      ((real_of_num:num->real)1))))) [8]
        by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (SPEC (parse_term "n:num")
     (Miz3_import_facts.get "@binding:realarith.ml:145:4:REAL_POS:0"))),7;
      (real_le:real->real->bool)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))
      ((real_mul:real->real->real)
       ((real_of_num:num->real)((N:num) + 1))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)(2 * ((N:num) + 1))))) [9]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_ADD]),8;
      (real_le:real->real->bool)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))
      ((sum:(num->bool)->(num->real)->real)
       (((N:num) + 1) + 1..2 * ((N:num) + 1))
      (\(i:num).
           (real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(2 * ((N:num) + 1))))) [10]
        by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [SUM_CONST_NUMSEG; ARITH_RULE (parse_term "(2 * x + 1) - (x + 1) = x")]),9;
      !(i:num).
          (i:num) <= 2 * ((N:num) + 1)
          ==> ((N:num) + 1) + 1 <= (i:num)
          ==> (real_le:real->real->bool)
              ((\(i:num).
                    (real_div:real->real->real)
                    ((real_of_num:num->real)1)
                    ((real_of_num:num->real)(2 * ((N:num) + 1))))
              (i:num))
              ((\(i:num).
                    (real_div:real->real->real)
                    ((real_of_num:num->real)1)
                    ((real_of_num:num->real)(i:num)))
              (i:num)) [11]
      proof
        let i be num;
        assume (i:num) <= 2 * ((N:num) + 1) [12];
        assume ((N:num) + 1) + 1 <= (i:num) [13];
        (i:num) <= 2 * ((N:num) + 1) /\ ((N:num) + 1) + 1 <= (i:num)
        ==> 0 < (i:num) /\ (i:num) <= 2 * ((N:num) + 1) [14]
          from ARITH_TAC;
        (i:num) <= 2 * ((N:num) + 1) /\ ((N:num) + 1) + 1 <= (i:num)
        ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
            ((real_of_num:num->real)(i:num)) /\
            (real_le:real->real->bool) ((real_of_num:num->real)(i:num))
            ((real_of_num:num->real)(2 * ((N:num) + 1))) [15]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_OF_NUM_LE; REAL_OF_NUM_LT]),14;
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_of_num:num->real)(i:num)) /\
        (real_le:real->real->bool) ((real_of_num:num->real)(i:num))
        ((real_of_num:num->real)(2 * ((N:num) + 1))) [16]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),13,12,15;
        (real_le:real->real->bool)
        ((real_inv:real->real)
        ((real_of_num:num->real)(2 * ((N:num) + 1))))
        ((real_inv:real->real) ((real_of_num:num->real)(i:num))) [17]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),13,12,16;
      qed
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [real_div; REAL_MUL_LID])),13,12,17;
      !(i:num).
          ((N:num) + 1) + 1 <= (i:num) /\ (i:num) <= 2 * ((N:num) + 1)
          ==> (real_le:real->real->bool)
              ((\(i:num).
                    (real_div:real->real->real)
                    ((real_of_num:num->real)1)
                    ((real_of_num:num->real)(2 * ((N:num) + 1))))
              (i:num))
              ((\(i:num).
                    (real_div:real->real->real)
                    ((real_of_num:num->real)1)
                    ((real_of_num:num->real)(i:num)))
              (i:num)) [18]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC)),11;
      (real_le:real->real->bool)
      ((sum:(num->bool)->(num->real)->real)
       (((N:num) + 1) + 1..2 * ((N:num) + 1))
      (\(i:num).
           (real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(2 * ((N:num) + 1)))))
      ((sum:(num->bool)->(num->real)->real)
       (((N:num) + 1) + 1..2 * ((N:num) + 1))
      (\(i:num).
           (real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(i:num)))) [19]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SUM_LE_NUMSEG),18;
      (real_le:real->real->bool)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))
      ((sum:(num->bool)->(num->real)->real)
       (((N:num) + 1) + 1..2 * ((N:num) + 1))
      (\(i:num).
           (real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(2 * ((N:num) + 1))))) /\
      (real_le:real->real->bool)
      ((sum:(num->bool)->(num->real)->real)
       (((N:num) + 1) + 1..2 * ((N:num) + 1))
      (\(i:num).
           (real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(2 * ((N:num) + 1)))))
      ((sum:(num->bool)->(num->real)->real)
       (((N:num) + 1) + 1..2 * ((N:num) + 1))
      (\(i:num).
           (real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(i:num)))) [20]
        by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),10,19;
      ?(y:real).
          (real_le:real->real->bool)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)2))
          (y:real) /\
          (real_le:real->real->bool) (y:real)
          ((sum:(num->bool)->(num->real)->real)
           (((N:num) + 1) + 1..2 * ((N:num) + 1))
          (\(i:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)(i:num)))) [21]
        by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC
  (parse_term "sum((N + 1) + 1 .. 2 * (N + 1)) (\\i. &1 / &(2 * (N + 1)))")),20;
      (real_le:real->real->bool)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))
      ((sum:(num->bool)->(num->real)->real)
       (((N:num) + 1) + 1..2 * ((N:num) + 1))
      (\(i:num).
           (real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(i:num)))) [22]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (Miz3_import_facts.get "@binding:realax.ml:1742:36:REAL_LE_TRANS:0")),21;
      (real_le:real->real->bool)
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)2))
      ((sum:(num->bool)->(num->real)->real)
       (((N:num) + 1) + 1..((N:num) + 1) + (N:num) + 1)
      (\(i:num).
           (real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(i:num)))) [23]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM MULT_2]),22;
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((real_add:real->real->real)
        ((sum:(num->bool)->(num->real)->real) (1..(N:num) + 1)
        (\(i:num).
             (real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(i:num))))
       ((sum:(num->bool)->(num->real)->real)
        (((N:num) + 1) + 1..((N:num) + 1) + (N:num) + 1)
       (\(i:num).
            (real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)(i:num)))))
      (s:real)))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)4))
      ==> ~(real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real)
            ((sum:(num->bool)->(num->real)->real) (1..(N:num) + 1)
            (\(i:num).
                 (real_div:real->real->real) ((real_of_num:num->real)1)
                 ((real_of_num:num->real)(i:num))))
           (s:real)))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)4)) [24]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (REAL_ARITH
     (parse_term
        "&1 / &2 <= y\n    ==> abs((x + y) - s) < &1 / &4 ==> ~(abs(x - s) < &1 / &4)"))),23;
      (real_lt:real->real->bool)
      ((real_abs:real->real)
      ((real_sub:real->real->real)
       ((sum:(num->bool)->(num->real)->real)
        (1..((N:num) + 1) + (N:num) + 1)
       (\(i:num).
            (real_div:real->real->real) ((real_of_num:num->real)1)
            ((real_of_num:num->real)(i:num))))
      (s:real)))
      ((real_div:real->real->real) ((real_of_num:num->real)1)
      ((real_of_num:num->real)4))
      ==> ~(real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real)
            ((sum:(num->bool)->(num->real)->real) (1..(N:num) + 1)
            (\(i:num).
                 (real_div:real->real->real) ((real_of_num:num->real)1)
                 ((real_of_num:num->real)(i:num))))
           (s:real)))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)4)) [25]
        by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [SUM_ADD_SPLIT; ARITH_RULE (parse_term "1 <= (N + 1) + 1")]),24;
      ((N:num) <= ((N:num) + 1) + (N:num) + 1
       ==> (real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real)
            ((sum:(num->bool)->(num->real)->real)
             (1..((N:num) + 1) + (N:num) + 1)
            (\(i:num).
                 (real_div:real->real->real) ((real_of_num:num->real)1)
                 ((real_of_num:num->real)(i:num))))
           (s:real)))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)4)))
      ==> ~(real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real)
            ((sum:(num->bool)->(num->real)->real) (1..(N:num) + 1)
            (\(i:num).
                 (real_div:real->real->real) ((real_of_num:num->real)1)
                 ((real_of_num:num->real)(i:num))))
           (s:real)))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)4)) [26]
        by MIZ3_HOL_BRANCHES [] 2 (ANTS_TAC),6,25;
      ~(real_lt:real->real->bool)
       ((real_abs:real->real)
       ((real_sub:real->real->real)
        ((sum:(num->bool)->(num->real)->real) (1..(N:num) + 1)
        (\(i:num).
             (real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(i:num))))
       (s:real)))
       ((real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)4)) [27]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "(N + 1) + (N + 1)")))),5,26;
      ((N:num) <= (N:num) + 1
       ==> (real_lt:real->real->bool)
           ((real_abs:real->real)
           ((real_sub:real->real->real)
            ((sum:(num->bool)->(num->real)->real) (1..(N:num) + 1)
            (\(i:num).
                 (real_div:real->real->real) ((real_of_num:num->real)1)
                 ((real_of_num:num->real)(i:num))))
           (s:real)))
           ((real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)4)))
      ==> (F:bool) [28]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LE_ADD]),5,27;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (SPEC (parse_term "N + 1")))),5,28;
    ~(?(N:num).
          !(n:num).
              (N:num) <= (n:num)
              ==> (real_lt:real->real->bool)
                  ((real_abs:real->real)
                  ((real_sub:real->real->real)
                   ((sum:(num->bool)->(num->real)->real) (1..(n:num))
                   (\(i:num).
                        (real_div:real->real->real)
                        ((real_of_num:num->real)1)
                        ((real_of_num:num->real)(i:num))))
                  (s:real)))
                  ((real_div:real->real->real)
                   ((real_of_num:num->real)1)
                  ((real_of_num:num->real)4))) [29]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),4;
    ((real_lt:real->real->bool) ((real_of_num:num->real)0)
     ((real_div:real->real->real) ((real_of_num:num->real)1)
     ((real_of_num:num->real)4))
     ==> (?(N:num).
              !(n:num).
                  (N:num) <= (n:num)
                  ==> (real_lt:real->real->bool)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real)
                       ((sum:(num->bool)->(num->real)->real)
                        (1..(n:num))
                       (\(i:num).
                            (real_div:real->real->real)
                            ((real_of_num:num->real)1)
                            ((real_of_num:num->real)(i:num))))
                      (s:real)))
                      ((real_div:real->real->real)
                       ((real_of_num:num->real)1)
                      ((real_of_num:num->real)4))))
    ==> (F:bool) [30]
      by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),29;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "&1 / &4")))),3,30;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Formulation in terms of limits.                                           *)
(* ------------------------------------------------------------------------- *)

needs "Library/analysis.ml";;

let HARMONIC_DIVERGES' = Miz3_inline.prove
 (`~(convergent (\n. sum(1..n) (\i. &1 / &i)))`,
  ("@binding:100/divharmonic.ml:36:4:HARMONIC_DIVERGES':0", {miz|~convergent (\n. sum (1..n) (\i. &1 / &i)) by REWRITE_TAC [convergent; SEQ; GE; HARMONIC_DIVERGES];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Lower bound on the partial sums.                                          *)
(* ------------------------------------------------------------------------- *)

let HARMONIC_LEMMA = Miz3_inline.prove
 (`!m. sum(1..2 EXP m) (\n. &1 / &n) >= &m / &2`,
  ("@binding:100/divharmonic.ml:44:4:HARMONIC_LEMMA:0", {miz|!(m:num).
    (real_ge:real->real->bool)
    ((sum:(num->bool)->(num->real)->real) (1..2 EXP (m:num))
    (\(n:num).
         (real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)(n:num))))
    ((real_div:real->real->real) ((real_of_num:num->real)(m:num))
    ((real_of_num:num->real)2)) [1]
proof
  (real_le:real->real->bool)
  ((real_div:real->real->real) ((real_of_num:num->real)0)
  ((real_of_num:num->real)2))
  ((real_div:real->real->real) ((real_of_num:num->real)1)
  ((real_of_num:num->real)1)) [2] by CONV_TAC REAL_RAT_REDUCE_CONV;
  (real_le:real->real->bool)
  ((real_div:real->real->real) ((real_of_num:num->real)0)
  ((real_of_num:num->real)2))
  ((sum:(num->bool)->(num->real)->real) (1..2 EXP 0)
  (\(n:num).
       (real_div:real->real->real) ((real_of_num:num->real)1)
       ((real_of_num:num->real)(n:num)))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXP; MULT_2; SUM_SING_NUMSEG]),2;
  !(m:num).
      (real_le:real->real->bool)
      ((real_div:real->real->real) ((real_of_num:num->real)(m:num))
      ((real_of_num:num->real)2))
      ((sum:(num->bool)->(num->real)->real) (1..2 EXP (m:num))
      (\(n:num).
           (real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(n:num))))
      ==> (real_le:real->real->bool)
          ((real_div:real->real->real)
           ((real_of_num:num->real)((SUC:num->num) (m:num)))
          ((real_of_num:num->real)2))
          ((sum:(num->bool)->(num->real)->real)
           (1..2 EXP (SUC:num->num) (m:num))
          (\(n:num).
               (real_div:real->real->real) ((real_of_num:num->real)1)
               ((real_of_num:num->real)(n:num)))) [4]
  proof
    let m be num;
    assume (real_le:real->real->bool)
           ((real_div:real->real->real)
            ((real_of_num:num->real)(m:num))
           ((real_of_num:num->real)2))
           ((sum:(num->bool)->(num->real)->real) (1..2 EXP (m:num))
           (\(n:num).
                (real_div:real->real->real) ((real_of_num:num->real)1)
                ((real_of_num:num->real)(n:num)))) [5];
    ~((real_of_num:num->real)(2 EXP (m:num)) =
      (real_of_num:num->real)0)
    ==> (real_le:real->real->bool)
        ((real_sub:real->real->real)
         ((real_div:real->real->real)
          ((real_add:real->real->real) ((real_of_num:num->real)(m:num))
          ((real_of_num:num->real)1))
         ((real_of_num:num->real)2))
        ((real_div:real->real->real) ((real_of_num:num->real)(m:num))
        ((real_of_num:num->real)2)))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)(2 EXP (m:num)))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_of_num:num->real)(2 EXP (m:num)))))) [6]
      from CONV_TAC REAL_FIELD;
    ~(2 EXP (m:num) = 0)
    ==> (real_le:real->real->bool)
        ((real_sub:real->real->real)
         ((real_div:real->real->real)
          ((real_add:real->real->real) ((real_of_num:num->real)(m:num))
          ((real_of_num:num->real)1))
         ((real_of_num:num->real)2))
        ((real_div:real->real->real) ((real_of_num:num->real)(m:num))
        ((real_of_num:num->real)2)))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)(2 EXP (m:num)))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_of_num:num->real)(2 EXP (m:num)))))) [7]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_EQ]),6;
    (2 EXP (m:num) = 0) = (2 = 0 /\ ~((m:num) = 0))
    ==> (real_le:real->real->bool)
        ((real_sub:real->real->real)
         ((real_div:real->real->real)
          ((real_add:real->real->real) ((real_of_num:num->real)(m:num))
          ((real_of_num:num->real)1))
         ((real_of_num:num->real)2))
        ((real_div:real->real->real) ((real_of_num:num->real)(m:num))
        ((real_of_num:num->real)2)))
        ((real_mul:real->real->real)
         ((real_of_num:num->real)(2 EXP (m:num)))
        ((real_div:real->real->real) ((real_of_num:num->real)1)
        ((real_mul:real->real->real) ((real_of_num:num->real)2)
        ((real_of_num:num->real)(2 EXP (m:num)))))) [8]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ARITH]),7;
    (real_le:real->real->bool)
    ((real_sub:real->real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(m:num))
      ((real_of_num:num->real)1))
     ((real_of_num:num->real)2))
    ((real_div:real->real->real) ((real_of_num:num->real)(m:num))
    ((real_of_num:num->real)2)))
    ((real_mul:real->real->real)
     ((real_of_num:num->real)(2 EXP (m:num)))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_mul:real->real->real) ((real_of_num:num->real)2)
    ((real_of_num:num->real)(2 EXP (m:num)))))) [9]
      by MIZ3_HOL_BRANCHES [] 1 (MP_TAC (SPECL [parse_term "2"; parse_term "m:num"] EXP_EQ_0)),8;
    (real_le:real->real->bool)
    ((real_sub:real->real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(m:num))
      ((real_of_num:num->real)1))
     ((real_of_num:num->real)2))
    ((real_div:real->real->real) ((real_of_num:num->real)(m:num))
    ((real_of_num:num->real)2)))
    ((real_mul:real->real->real)
     ((real_of_num:num->real)(2 EXP (m:num)))
    ((real_div:real->real->real) ((real_of_num:num->real)1)
    ((real_of_num:num->real)(2 * 2 EXP (m:num))))) [10]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_MUL]),9;
    (real_le:real->real->bool)
    ((real_sub:real->real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(m:num))
      ((real_of_num:num->real)1))
     ((real_of_num:num->real)2))
    ((real_div:real->real->real) ((real_of_num:num->real)(m:num))
    ((real_of_num:num->real)2)))
    ((sum:(num->bool)->(num->real)->real)
     (2 EXP (m:num) + 1..2 EXP (SUC:num->num) (m:num))
    (\(n:num).
         (real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)(2 EXP (SUC:num->num) (m:num))))) [11] by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [SUM_CONST_NUMSEG;
  EXP;
  ARITH_RULE (parse_term "(2 * x + 1) - (x + 1) = x")]),10;
    !(i:num).
        (i:num) <= 2 EXP (SUC:num->num) (m:num)
        ==> 2 EXP (m:num) + 1 <= (i:num)
        ==> (real_le:real->real->bool)
            ((\(n:num).
                  (real_div:real->real->real)
                  ((real_of_num:num->real)1)
                  ((real_of_num:num->real)(2 EXP
                                           (SUC:num->num) (m:num))))
            (i:num))
            ((\(n:num).
                  (real_div:real->real->real)
                  ((real_of_num:num->real)1)
                  ((real_of_num:num->real)(n:num)))
            (i:num)) [12]
    proof
      let i be num;
      assume (i:num) <= 2 EXP (SUC:num->num) (m:num) [13];
      assume 2 EXP (m:num) + 1 <= (i:num) [14];
      (i:num) <= 2 EXP (SUC:num->num) (m:num) /\
      2 EXP (m:num) + 1 <= (i:num)
      ==> 0 < (i:num) /\ (i:num) <= 2 EXP (SUC:num->num) (m:num) [15]
        from ARITH_TAC;
      (i:num) <= 2 EXP (SUC:num->num) (m:num) /\
      2 EXP (m:num) + 1 <= (i:num)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((real_of_num:num->real)(i:num)) /\
          (real_le:real->real->bool) ((real_of_num:num->real)(i:num))
          ((real_of_num:num->real)(2 EXP (SUC:num->num) (m:num))) [16]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [REAL_OF_NUM_LE; REAL_OF_NUM_LT]),15;
      (real_lt:real->real->bool) ((real_of_num:num->real)0)
      ((real_of_num:num->real)(i:num)) /\
      (real_le:real->real->bool) ((real_of_num:num->real)(i:num))
      ((real_of_num:num->real)(2 EXP (SUC:num->num) (m:num))) [17]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),14,13,16;
      (real_le:real->real->bool)
      ((real_inv:real->real)
      ((real_of_num:num->real)(2 EXP (SUC:num->num) (m:num))))
      ((real_inv:real->real) ((real_of_num:num->real)(i:num))) [18]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC REAL_LE_INV2),14,13,17;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [real_div; REAL_MUL_LID])),14,13,18;
    !(i:num).
        2 EXP (m:num) + 1 <= (i:num) /\
        (i:num) <= 2 EXP (SUC:num->num) (m:num)
        ==> (real_le:real->real->bool)
            ((\(n:num).
                  (real_div:real->real->real)
                  ((real_of_num:num->real)1)
                  ((real_of_num:num->real)(2 EXP
                                           (SUC:num->num) (m:num))))
            (i:num))
            ((\(n:num).
                  (real_div:real->real->real)
                  ((real_of_num:num->real)1)
                  ((real_of_num:num->real)(n:num)))
            (i:num)) [19]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC)),12;
    (real_le:real->real->bool)
    ((sum:(num->bool)->(num->real)->real)
     (2 EXP (m:num) + 1..2 EXP (SUC:num->num) (m:num))
    (\(n:num).
         (real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)(2 EXP (SUC:num->num) (m:num)))))
    ((sum:(num->bool)->(num->real)->real)
     (2 EXP (m:num) + 1..2 EXP (SUC:num->num) (m:num))
    (\(n:num).
         (real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)(n:num)))) [20]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SUM_LE_NUMSEG),19;
    (real_le:real->real->bool)
    ((real_sub:real->real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(m:num))
      ((real_of_num:num->real)1))
     ((real_of_num:num->real)2))
    ((real_div:real->real->real) ((real_of_num:num->real)(m:num))
    ((real_of_num:num->real)2)))
    ((sum:(num->bool)->(num->real)->real)
     (2 EXP (m:num) + 1..2 EXP (SUC:num->num) (m:num))
    (\(n:num).
         (real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)(2 EXP (SUC:num->num) (m:num))))) /\
    (real_le:real->real->bool)
    ((sum:(num->bool)->(num->real)->real)
     (2 EXP (m:num) + 1..2 EXP (SUC:num->num) (m:num))
    (\(n:num).
         (real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)(2 EXP (SUC:num->num) (m:num)))))
    ((sum:(num->bool)->(num->real)->real)
     (2 EXP (m:num) + 1..2 EXP (SUC:num->num) (m:num))
    (\(n:num).
         (real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)(n:num)))) [21]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),11,20;
    ?(y:real).
        (real_le:real->real->bool)
        ((real_sub:real->real->real)
         ((real_div:real->real->real)
          ((real_add:real->real->real) ((real_of_num:num->real)(m:num))
          ((real_of_num:num->real)1))
         ((real_of_num:num->real)2))
        ((real_div:real->real->real) ((real_of_num:num->real)(m:num))
        ((real_of_num:num->real)2)))
        (y:real) /\
        (real_le:real->real->bool) (y:real)
        ((sum:(num->bool)->(num->real)->real)
         (2 EXP (m:num) + 1..2 EXP (SUC:num->num) (m:num))
        (\(n:num).
             (real_div:real->real->real) ((real_of_num:num->real)1)
             ((real_of_num:num->real)(n:num)))) [22]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC
  (parse_term "sum(2 EXP m + 1..2 EXP (SUC m))(\\n. &1 / &(2 EXP (SUC m)))")),21;
    (real_le:real->real->bool)
    ((real_sub:real->real->real)
     ((real_div:real->real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)(m:num))
      ((real_of_num:num->real)1))
     ((real_of_num:num->real)2))
    ((real_div:real->real->real) ((real_of_num:num->real)(m:num))
    ((real_of_num:num->real)2)))
    ((sum:(num->bool)->(num->real)->real)
     (2 EXP (m:num) + 1..2 EXP (SUC:num->num) (m:num))
    (\(n:num).
         (real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)(n:num)))) [23]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC REAL_LE_TRANS),22;
    (real_le:real->real->bool)
    ((real_sub:real->real->real)
     ((real_div:real->real->real)
      ((real_of_num:num->real)((SUC:num->num) (m:num)))
     ((real_of_num:num->real)2))
    ((real_div:real->real->real) ((real_of_num:num->real)(m:num))
    ((real_of_num:num->real)2)))
    ((sum:(num->bool)->(num->real)->real)
     (2 EXP (m:num) + 1..2 EXP (m:num) + 2 EXP (m:num))
    (\(n:num).
         (real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)(n:num)))) [24]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM REAL_OF_NUM_SUC; GSYM (CONJUNCT2 EXP); GSYM MULT_2]),23;
    (real_le:real->real->bool)
    ((real_div:real->real->real)
     ((real_of_num:num->real)((SUC:num->num) (m:num)))
    ((real_of_num:num->real)2))
    ((real_add:real->real->real)
     ((sum:(num->bool)->(num->real)->real) (1..2 EXP (m:num))
     (\(n:num).
          (real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)(n:num))))
    ((sum:(num->bool)->(num->real)->real)
     (2 EXP (m:num) + 1..2 EXP (m:num) + 2 EXP (m:num))
    (\(n:num).
         (real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)(n:num))))) [25]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP
        (ARITH_RULE (parse_term "a <= x ==> b - a <= y ==> b <= x + y"))))),5,24;
    (real_le:real->real->bool)
    ((real_div:real->real->real)
     ((real_of_num:num->real)((SUC:num->num) (m:num)))
    ((real_of_num:num->real)2))
    ((sum:(num->bool)->(num->real)->real)
     (1..2 EXP (m:num) + 2 EXP (m:num))
    (\(n:num).
         (real_div:real->real->real) ((real_of_num:num->real)1)
         ((real_of_num:num->real)(n:num)))) [26]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [SUM_ADD_SPLIT; ARITH_RULE (parse_term "1 <= 2 EXP m + 1")]),5,25;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXP; MULT_2; SUM_SING_NUMSEG]),5,26;
  !(m:num).
      (real_le:real->real->bool)
      ((real_div:real->real->real) ((real_of_num:num->real)(m:num))
      ((real_of_num:num->real)2))
      ((sum:(num->bool)->(num->real)->real) (1..2 EXP (m:num))
      (\(n:num).
           (real_div:real->real->real) ((real_of_num:num->real)1)
           ((real_of_num:num->real)(n:num)))) [27]
    by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),3,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_ge]),27;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Germ of an alternative proof.                                             *)
(* ------------------------------------------------------------------------- *)

needs "Library/transc.ml";;

let LOG_BOUND = Miz3_inline.prove
 (`&0 < x /\ x < &1 ==> ln(&1 + x) >= x / &2`,
  ("@binding:100/divharmonic.ml:72:4:LOG_BOUND:0", {miz|parameter x be real;
(real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
(real_lt:real->real->bool) (x:real) ((real_of_num:num->real)1)
==> (real_ge:real->real->bool)
    ((ln:real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)1) (x:real)))
    ((real_div:real->real->real) (x:real) ((real_of_num:num->real)2)) [1]
proof
  (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)1)
  ==> (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
  ==> (real_le:real->real->bool)
      ((real_div:real->real->real) (x:real) ((real_of_num:num->real)2))
      ((ln:real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1) (x:real))) [2]
  proof
    assume (real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)1) [3];
    assume (real_lt:real->real->bool) ((real_of_num:num->real)0)
           (x:real) [4];
    (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)1) /\
    (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real)
    ==> ((real_le:real->real->bool) ((real_of_num:num->real)0)
         ((real_div:real->real->real) (x:real)
         ((real_of_num:num->real)2)) /\
         (real_le:real->real->bool)
         ((real_div:real->real->real) (x:real)
         ((real_of_num:num->real)2))
         ((real_inv:real->real) ((real_of_num:num->real)2))
         ==> (real_le:real->real->bool)
             ((exp:real->real)
             ((real_div:real->real->real) (x:real)
             ((real_of_num:num->real)2)))
             ((real_add:real->real->real) ((real_of_num:num->real)1)
             ((real_mul:real->real->real) ((real_of_num:num->real)2)
             ((real_div:real->real->real) (x:real)
             ((real_of_num:num->real)2)))))
    ==> (real_le:real->real->bool)
        ((exp:real->real)
        ((real_div:real->real->real) (x:real)
        ((real_of_num:num->real)2)))
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        (x:real)) [5] from ARITH_TAC;
    ((real_le:real->real->bool) ((real_of_num:num->real)0)
     ((real_div:real->real->real) (x:real) ((real_of_num:num->real)2)) /\
     (real_le:real->real->bool)
     ((real_div:real->real->real) (x:real) ((real_of_num:num->real)2))
     ((real_inv:real->real) ((real_of_num:num->real)2))
     ==> (real_le:real->real->bool)
         ((exp:real->real)
         ((real_div:real->real->real) (x:real)
         ((real_of_num:num->real)2)))
         ((real_add:real->real->real) ((real_of_num:num->real)1)
         ((real_mul:real->real->real) ((real_of_num:num->real)2)
         ((real_div:real->real->real) (x:real)
         ((real_of_num:num->real)2)))))
    ==> (real_le:real->real->bool)
        ((exp:real->real)
        ((real_div:real->real->real) (x:real)
        ((real_of_num:num->real)2)))
        ((real_add:real->real->real) ((real_of_num:num->real)1)
        (x:real)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),4,3,5;
    (real_le:real->real->bool)
    ((exp:real->real)
    ((real_div:real->real->real) (x:real) ((real_of_num:num->real)2)))
    ((real_add:real->real->real) ((real_of_num:num->real)1) (x:real)) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPEC (parse_term "x / &2") REAL_EXP_BOUND_LEMMA)),4,3,6;
    (real_le:real->real->bool)
    ((ln:real->real)
    ((exp:real->real)
    ((real_div:real->real->real) (x:real) ((real_of_num:num->real)2))))
    ((ln:real->real)
    ((real_add:real->real->real) ((real_of_num:num->real)1) (x:real))) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [LN_MONO_LE; REAL_EXP_POS_LT; REAL_LT_ADD; REAL_LT_01]),4,3,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM LN_EXP]),4,3,8;
  (real_lt:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
  (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)1)
  ==> (real_le:real->real->bool)
      ((real_div:real->real->real) (x:real) ((real_of_num:num->real)2))
      ((ln:real->real)
      ((real_add:real->real->real) ((real_of_num:num->real)1) (x:real))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [real_ge]),9;
|miz}));;

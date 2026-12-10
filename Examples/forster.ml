prioritize_num();;

let FORSTER_PUZZLE = Miz3_inline.prove
 (`(!n. f(n + 1) > f(f(n))) ==> !n. f(n) = n`,
  ("@binding:Examples/forster.ml:3:4:FORSTER_PUZZLE:0", {miz|parameter f be num->num;
(!(n:num).
     (f:num->num) ((n:num) + 1) > (f:num->num) ((f:num->num) (n:num)))
==> (!(n:num). (f:num->num) (n:num) = (n:num)) [1]
proof
  (!(n:num).
       (f:num->num) ((f:num->num) (n:num)) <
       (f:num->num) ((SUC:num->num) (n:num)))
  ==> (!(n:num). (f:num->num) (n:num) = (n:num)) [2]
  proof
    assume !(n:num).
               (f:num->num) ((f:num->num) (n:num)) <
               (f:num->num) ((SUC:num->num) (n:num)) [3];
    !(m:num).
        (f:num->num) (m:num) < 0 ==> (m:num) <= (f:num->num) (m:num) [4]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LT]),3;
    !(n:num).
        (!(m:num).
             (f:num->num) (m:num) < (n:num)
             ==> (m:num) <= (f:num->num) (m:num))
        ==> (!(m:num).
                 (f:num->num) (m:num) < (SUC:num->num) (n:num)
                 ==> (m:num) <= (f:num->num) (m:num)) [5]
    proof
      let n be num;
      assume !(m:num).
                 (f:num->num) (m:num) < (n:num)
                 ==> (m:num) <= (f:num->num) (m:num) [6];
      (f:num->num) 0 = (n:num) \/ (f:num->num) 0 < (n:num)
      ==> 0 <= (f:num->num) 0 [7]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LE_0; LE_SUC_LT; LET_TRANS]),3,6;
      !(m:num).
          ((f:num->num) (m:num) = (n:num) \/
           (f:num->num) (m:num) < (n:num)
           ==> (m:num) <= (f:num->num) (m:num))
          ==> (f:num->num) ((SUC:num->num) (m:num)) = (n:num) \/
              (f:num->num) ((SUC:num->num) (m:num)) < (n:num)
          ==> (SUC:num->num) (m:num) <=
              (f:num->num) ((SUC:num->num) (m:num)) [8]
      proof
        let m be num;
        assume (f:num->num) (m:num) = (n:num) \/
               (f:num->num) (m:num) < (n:num)
               ==> (m:num) <= (f:num->num) (m:num) [9];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [LE_0; LE_SUC_LT; LET_TRANS]),3,6,9;
      !(m:num).
          (f:num->num) (m:num) = (n:num) \/
          (f:num->num) (m:num) < (n:num)
          ==> (m:num) <= (f:num->num) (m:num) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),3,6,7,8;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LT]),3,6,10;
    !(n:num) (m:num).
        (f:num->num) (m:num) < (n:num)
        ==> (m:num) <= (f:num->num) (m:num) [11]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),3,4,5;
    (!(n:num) (m:num).
         (f:num->num) (m:num) < (n:num)
         ==> (m:num) <= (f:num->num) (m:num))
    ==> (!(n:num). (f:num->num) (n:num) = (n:num)) [12]
    proof
      assume !(n:num) (m:num).
                 (f:num->num) (m:num) < (n:num)
                 ==> (m:num) <= (f:num->num) (m:num) [13];
      !(n:num). (n:num) <= (f:num->num) (n:num) [14]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LT]),3,13;
      (!(n:num). (n:num) <= (f:num->num) (n:num))
      ==> (!(n:num). (f:num->num) (n:num) = (n:num)) [15]
      proof
        assume !(n:num). (n:num) <= (f:num->num) (n:num) [16];
        !(n:num).
            (f:num->num) (n:num) <
            (f:num->num) ((SUC:num->num) (n:num)) [17]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [LET_TRANS]),3,13,16;
        (!(n:num).
             (f:num->num) (n:num) <
             (f:num->num) ((SUC:num->num) (n:num)))
        ==> (!(n:num). (f:num->num) (n:num) = (n:num)) [18]
        proof
          assume !(n:num).
                     (f:num->num) (n:num) <
                     (f:num->num) ((SUC:num->num) (n:num)) [19];
          !(m:num) (n:num).
              (m:num) < (n:num)
              ==> (f:num->num) (m:num) < (f:num->num) (n:num) [20]
          proof
            let m be num;
            (m:num) < 0 ==> (f:num->num) (m:num) < (f:num->num) 0 [21]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LT; LT_TRANS]),3,13,16,19;
            !(n:num).
                ((m:num) < (n:num)
                 ==> (f:num->num) (m:num) < (f:num->num) (n:num))
                ==> (m:num) < (SUC:num->num) (n:num)
                ==> (f:num->num) (m:num) <
                    (f:num->num) ((SUC:num->num) (n:num)) [22]
            proof
              let n be num;
              assume (m:num) < (n:num)
                     ==> (f:num->num) (m:num) < (f:num->num) (n:num) [23];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LT; LT_TRANS]),3,13,16,19,23;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (INDUCT_TAC),3,13,16,19,21,22;
          (!(m:num) (n:num).
               (m:num) < (n:num)
               ==> (f:num->num) (m:num) < (f:num->num) (n:num))
          ==> (!(n:num). (f:num->num) (n:num) = (n:num)) [24]
          proof
            assume !(m:num) (n:num).
                       (m:num) < (n:num)
                       ==> (f:num->num) (m:num) < (f:num->num) (n:num) [25];
            !(m:num) (n:num).
                ((f:num->num) (m:num) < (f:num->num) (n:num)) =
                ((m:num) < (n:num)) [26]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LT_CASES; LT_ANTISYM; LT_REFL]),3,13,16,19,25;
            (!(m:num) (n:num).
                 ((f:num->num) (m:num) < (f:num->num) (n:num)) =
                 ((m:num) < (n:num)))
            ==> (!(n:num). (f:num->num) (n:num) = (n:num)) [27]
            proof
              assume !(m:num) (n:num).
                         ((f:num->num) (m:num) < (f:num->num) (n:num)) =
                         ((m:num) < (n:num)) [28];
              !(n:num). (f:num->num) (n:num) = (n:num) [29]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LE_ANTISYM; LT_SUC_LE]),3,13,16,19,25,28;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ALL_TAC),3,13,16,19,25,28,29;
            !(n:num). (f:num->num) (n:num) = (n:num) [30]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!m n. (f m < f n) <=> m < n") ASSUME_TAC),3,13,16,19,25,26,27;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),3,13,16,19,25,30;
          !(n:num). (f:num->num) (n:num) = (n:num) [31]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!m n. m < n ==> f(m) < f(n)") ASSUME_TAC),3,13,16,19,20,24;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),3,13,16,19,31;
        !(n:num). (f:num->num) (n:num) = (n:num) [32]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n. f(n) < f(SUC n)") ASSUME_TAC),3,13,16,17,18;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),3,13,16,32;
      !(n:num). (f:num->num) (n:num) = (n:num) [33]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "!n. n <= f n") ASSUME_TAC),3,13,14,15;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),3,13,33;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "!n m. f(m) < n ==> m <= f m") ASSUME_TAC),3,11,12;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GT; GSYM ADD1]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Alternative; shorter but less transparent and taking longer to run.       *)
(* ------------------------------------------------------------------------- *)

let FORSTER_PUZZLE = Miz3_inline.prove
 (`(!n. f(n + 1) > f(f(n))) ==> !n. f(n) = n`,
  ("@binding:Examples/forster.ml:23:4:FORSTER_PUZZLE:0", {miz|parameter f be num->num;
(!(n:num).
     (f:num->num) ((n:num) + 1) > (f:num->num) ((f:num->num) (n:num)))
==> (!(n:num). (f:num->num) (n:num) = (n:num)) [1]
proof
  (!(n:num).
       (f:num->num) ((f:num->num) (n:num)) <
       (f:num->num) ((SUC:num->num) (n:num)))
  ==> (!(n:num). (f:num->num) (n:num) = (n:num)) [2]
  proof
    assume !(n:num).
               (f:num->num) ((f:num->num) (n:num)) <
               (f:num->num) ((SUC:num->num) (n:num)) [3];
    !(m:num).
        (f:num->num) (m:num) < 0 ==> (m:num) <= (f:num->num) (m:num) [4]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LT]),3;
    !(n:num).
        (!(m:num).
             (f:num->num) (m:num) < (n:num)
             ==> (m:num) <= (f:num->num) (m:num))
        ==> (!(m:num).
                 (f:num->num) (m:num) < (SUC:num->num) (n:num)
                 ==> (m:num) <= (f:num->num) (m:num)) [5]
    proof
      let n be num;
      assume !(m:num).
                 (f:num->num) (m:num) < (n:num)
                 ==> (m:num) <= (f:num->num) (m:num) [6];
      (f:num->num) 0 = (n:num) \/ (f:num->num) 0 < (n:num)
      ==> 0 <= (f:num->num) 0 [7]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LE_0; LE_SUC_LT; LET_TRANS]),3,6;
      !(m:num).
          ((f:num->num) (m:num) = (n:num) \/
           (f:num->num) (m:num) < (n:num)
           ==> (m:num) <= (f:num->num) (m:num))
          ==> (f:num->num) ((SUC:num->num) (m:num)) = (n:num) \/
              (f:num->num) ((SUC:num->num) (m:num)) < (n:num)
          ==> (SUC:num->num) (m:num) <=
              (f:num->num) ((SUC:num->num) (m:num)) [8]
      proof
        let m be num;
        assume (f:num->num) (m:num) = (n:num) \/
               (f:num->num) (m:num) < (n:num)
               ==> (m:num) <= (f:num->num) (m:num) [9];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [LE_0; LE_SUC_LT; LET_TRANS]),3,6,9;
      !(m:num).
          (f:num->num) (m:num) = (n:num) \/
          (f:num->num) (m:num) < (n:num)
          ==> (m:num) <= (f:num->num) (m:num) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),3,6,7,8;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LT]),3,6,10;
    !(n:num) (m:num).
        (f:num->num) (m:num) < (n:num)
        ==> (m:num) <= (f:num->num) (m:num) [11]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),3,4,5;
    (!(n:num) (m:num).
         (f:num->num) (m:num) < (n:num)
         ==> (m:num) <= (f:num->num) (m:num))
    ==> (!(n:num). (f:num->num) (n:num) = (n:num)) [12]
    proof
      assume !(n:num) (m:num).
                 (f:num->num) (m:num) < (n:num)
                 ==> (m:num) <= (f:num->num) (m:num) [13];
      !(n:num). (n:num) <= (f:num->num) (n:num) [14]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LT]),3,13;
      (!(n:num). (n:num) <= (f:num->num) (n:num))
      ==> (!(n:num). (f:num->num) (n:num) = (n:num)) [15]
      proof
        assume !(n:num). (n:num) <= (f:num->num) (n:num) [16];
        !(n:num).
            (f:num->num) (n:num) <
            (f:num->num) ((SUC:num->num) (n:num)) [17]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [LET_TRANS]),3,13,16;
        (!(n:num).
             (f:num->num) (n:num) <
             (f:num->num) ((SUC:num->num) (n:num)))
        ==> (!(n:num). (f:num->num) (n:num) = (n:num)) [18]
        proof
          assume !(n:num).
                     (f:num->num) (n:num) <
                     (f:num->num) ((SUC:num->num) (n:num)) [19];
          !(m:num) (n:num).
              (m:num) < (n:num)
              ==> (f:num->num) (m:num) < (f:num->num) (n:num) [20]
          proof
            let m be num;
            (m:num) < 0 ==> (f:num->num) (m:num) < (f:num->num) 0 [21]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LT; LT_TRANS]),3,13,16,19;
            !(n:num).
                ((m:num) < (n:num)
                 ==> (f:num->num) (m:num) < (f:num->num) (n:num))
                ==> (m:num) < (SUC:num->num) (n:num)
                ==> (f:num->num) (m:num) <
                    (f:num->num) ((SUC:num->num) (n:num)) [22]
            proof
              let n be num;
              assume (m:num) < (n:num)
                     ==> (f:num->num) (m:num) < (f:num->num) (n:num) [23];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LT; LT_TRANS]),3,13,16,19,23;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (INDUCT_TAC),3,13,16,19,21,22;
          (!(m:num) (n:num).
               (m:num) < (n:num)
               ==> (f:num->num) (m:num) < (f:num->num) (n:num))
          ==> (!(n:num). (f:num->num) (n:num) = (n:num)) [24]
          proof
            assume !(m:num) (n:num).
                       (m:num) < (n:num)
                       ==> (f:num->num) (m:num) < (f:num->num) (n:num) [25];
            !(n:num). (f:num->num) (n:num) = (n:num) [26]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LE_ANTISYM; LT_CASES; LT_ANTISYM; LT_REFL; LT_SUC_LE]),3,13,16,19,25;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),3,13,16,19,25,26;
          !(n:num). (f:num->num) (n:num) = (n:num) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!m n. m < n ==> f(m) < f(n)") ASSUME_TAC),3,13,16,19,20,24;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),3,13,16,19,27;
        !(n:num). (f:num->num) (n:num) = (n:num) [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n. f(n) < f(SUC n)") ASSUME_TAC),3,13,16,17,18;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),3,13,16,28;
      !(n:num). (f:num->num) (n:num) = (n:num) [29]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "!n. n <= f n") ASSUME_TAC),3,13,14,15;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),3,13,29;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "!n m. f(m) < n ==> m <= f m") ASSUME_TAC),3,11,12;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GT; GSYM ADD1]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Robin Milner's proof.                                                     *)
(* ------------------------------------------------------------------------- *)

let FORSTER_PUZZLE = Miz3_inline.prove
 (`(!n. f(n + 1) > f(f(n))) ==> !n. f(n) = n`,
  ("@binding:Examples/forster.ml:41:4:FORSTER_PUZZLE:0", {miz|parameter f be num->num;
(!(n:num).
     (f:num->num) ((n:num) + 1) > (f:num->num) ((f:num->num) (n:num)))
==> (!(n:num). (f:num->num) (n:num) = (n:num)) [1]
proof
  (!(n:num).
       (f:num->num) ((f:num->num) (n:num)) <
       (f:num->num) ((SUC:num->num) (n:num)))
  ==> (!(n:num). (f:num->num) (n:num) = (n:num)) [2]
  proof
    assume !(n:num).
               (f:num->num) ((f:num->num) (n:num)) <
               (f:num->num) ((SUC:num->num) (n:num)) [3];
    !(n:num). 0 <= (f:num->num) ((n:num) + 0) [4]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LE_0; ADD_CLAUSES; LE_SUC_LT]),3;
    !(m:num).
        (!(n:num). (m:num) <= (f:num->num) ((n:num) + (m:num)))
        ==> (!(n:num).
                 (SUC:num->num) (m:num) <=
                 (f:num->num) ((n:num) + (SUC:num->num) (m:num))) [5]
    proof
      let m be num;
      assume !(n:num). (m:num) <= (f:num->num) ((n:num) + (m:num)) [6];
      !(n:num).
          (m:num) < (f:num->num) ((SUC:num->num) ((n:num) + (m:num))) [7]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LET_TRANS; SUB_ADD]),3,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE_0; ADD_CLAUSES; LE_SUC_LT]),3,6,7;
    !(m:num) (n:num). (m:num) <= (f:num->num) ((n:num) + (m:num)) [8]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),3,4,5;
    (!(m:num) (n:num). (m:num) <= (f:num->num) ((n:num) + (m:num)))
    ==> (!(n:num). (f:num->num) (n:num) = (n:num)) [9]
    proof
      assume !(m:num) (n:num).
                 (m:num) <= (f:num->num) ((n:num) + (m:num)) [10];
      !(n:num).
          (f:num->num) (n:num) < (f:num->num) ((SUC:num->num) (n:num)) [11]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LET_TRANS; LE_TRANS; ADD_CLAUSES]),3,10;
      (!(n:num).
           (f:num->num) (n:num) < (f:num->num) ((SUC:num->num) (n:num)))
      ==> (!(n:num). (f:num->num) (n:num) = (n:num)) [12]
      proof
        assume !(n:num).
                   (f:num->num) (n:num) <
                   (f:num->num) ((SUC:num->num) (n:num)) [13];
        !(m:num) (n:num).
            (m:num) <= (n:num)
            ==> (f:num->num) (m:num) <= (f:num->num) (n:num) [14]
        proof
          let m be num;
          (m:num) <= 0 ==> (f:num->num) (m:num) <= (f:num->num) 0 [15]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [LE; LE_REFL; LT_IMP_LE; LE_TRANS]),3,10,13;
          !(n:num).
              ((m:num) <= (n:num)
               ==> (f:num->num) (m:num) <= (f:num->num) (n:num))
              ==> (m:num) <= (SUC:num->num) (n:num)
              ==> (f:num->num) (m:num) <=
                  (f:num->num) ((SUC:num->num) (n:num)) [16]
          proof
            let n be num;
            assume (m:num) <= (n:num)
                   ==> (f:num->num) (m:num) <= (f:num->num) (n:num) [17];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LE; LE_REFL; LT_IMP_LE; LE_TRANS]),3,10,13,17;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (INDUCT_TAC),3,10,13,15,16;
        (!(m:num) (n:num).
             (m:num) <= (n:num)
             ==> (f:num->num) (m:num) <= (f:num->num) (n:num))
        ==> (!(n:num). (f:num->num) (n:num) = (n:num)) [18]
        proof
          assume !(m:num) (n:num).
                     (m:num) <= (n:num)
                     ==> (f:num->num) (m:num) <= (f:num->num) (n:num) [19];
          !(n:num).
              (f:num->num) (n:num) <= (n:num) /\
              (n:num) <= (f:num->num) (n:num) [20]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LT_SUC_LE; NOT_LT; ADD_CLAUSES]),3,10,13,19;
          !(n:num). (f:num->num) (n:num) = (n:num) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM LE_ANTISYM]),3,10,13,19,20;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),3,10,13,19,21;
        !(n:num). (f:num->num) (n:num) = (n:num) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!m n. m <= n ==> f(m) <= f(n)") ASSUME_TAC),3,10,13,14,18;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),3,10,13,22;
      !(n:num). (f:num->num) (n:num) = (n:num) [23]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "!n. f(n) < f(SUC n)") ASSUME_TAC),3,10,11,12;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),3,10,23;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "!m n. m <= f(n + m)") ASSUME_TAC),3,8,9;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GT; GSYM ADD1]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A variant of Robin's proof avoiding explicit use of addition.             *)
(* ------------------------------------------------------------------------- *)

let FORSTER_PUZZLE = Miz3_inline.prove
 (`(!n. f(n + 1) > f(f(n))) ==> !n. f(n) = n`,
  ("@binding:Examples/forster.ml:59:4:FORSTER_PUZZLE:0", {miz|parameter f be num->num;
(!(n:num).
     (f:num->num) ((n:num) + 1) > (f:num->num) ((f:num->num) (n:num)))
==> (!(n:num). (f:num->num) (n:num) = (n:num)) [1]
proof
  (!(n:num).
       (f:num->num) ((f:num->num) (n:num)) <
       (f:num->num) ((SUC:num->num) (n:num)))
  ==> (!(n:num). (f:num->num) (n:num) = (n:num)) [2]
  proof
    assume !(n:num).
               (f:num->num) ((f:num->num) (n:num)) <
               (f:num->num) ((SUC:num->num) (n:num)) [3];
    !(n:num). 0 <= (n:num) ==> 0 <= (f:num->num) (n:num) [4]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LE_0]),3;
    !(m:num).
        (!(n:num).
             (m:num) <= (n:num) ==> (m:num) <= (f:num->num) (n:num))
        ==> (!(n:num).
                 (SUC:num->num) (m:num) <= (n:num)
                 ==> (SUC:num->num) (m:num) <= (f:num->num) (n:num)) [5]
    proof
      let m be num;
      assume !(n:num).
                 (m:num) <= (n:num) ==> (m:num) <= (f:num->num) (n:num) [6];
      (SUC:num->num) (m:num) <= 0
      ==> (SUC:num->num) (m:num) <= (f:num->num) 0 [7]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LE; NOT_SUC]),3,6;
      !(n:num).
          ((SUC:num->num) (m:num) <= (n:num)
           ==> (SUC:num->num) (m:num) <= (f:num->num) (n:num))
          ==> (SUC:num->num) (m:num) <= (SUC:num->num) (n:num)
          ==> (SUC:num->num) (m:num) <=
              (f:num->num) ((SUC:num->num) (n:num)) [8]
      proof
        let n be num;
        assume (SUC:num->num) (m:num) <= (n:num)
               ==> (SUC:num->num) (m:num) <= (f:num->num) (n:num) [9];
        (SUC:num->num) (m:num) = (SUC:num->num) (n:num) \/
        (SUC:num->num) (m:num) <= (n:num)
        ==> (SUC:num->num) (m:num) <=
            (f:num->num) ((SUC:num->num) (n:num)) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [LE_SUC_LT; LET_TRANS; LE_REFL; LT_IMP_LE; LE_TRANS]),3,6,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LE; NOT_SUC]),3,6,9,10;
      !(n:num).
          (SUC:num->num) (m:num) <= (n:num)
          ==> (SUC:num->num) (m:num) <= (f:num->num) (n:num) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),3,6,7,8;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE_0]),3,6,11;
    !(m:num) (n:num).
        (m:num) <= (n:num) ==> (m:num) <= (f:num->num) (n:num) [12]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),3,4,5;
    (!(m:num) (n:num).
         (m:num) <= (n:num) ==> (m:num) <= (f:num->num) (n:num))
    ==> (!(n:num). (f:num->num) (n:num) = (n:num)) [13]
    proof
      assume !(m:num) (n:num).
                 (m:num) <= (n:num) ==> (m:num) <= (f:num->num) (n:num) [14];
      !(n:num).
          (f:num->num) (n:num) < (f:num->num) ((SUC:num->num) (n:num)) [15]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [NOT_LE]),3,14;
      (!(n:num).
           (f:num->num) (n:num) < (f:num->num) ((SUC:num->num) (n:num)))
      ==> (!(n:num). (f:num->num) (n:num) = (n:num)) [16]
      proof
        assume !(n:num).
                   (f:num->num) (n:num) <
                   (f:num->num) ((SUC:num->num) (n:num)) [17];
        !(m:num) (n:num).
            (m:num) <= (n:num)
            ==> (f:num->num) (m:num) <= (f:num->num) (n:num) [18]
        proof
          let m be num;
          (m:num) <= 0 ==> (f:num->num) (m:num) <= (f:num->num) 0 [19]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [LE; LE_REFL; LT_IMP_LE; LE_TRANS]),3,14,17;
          !(n:num).
              ((m:num) <= (n:num)
               ==> (f:num->num) (m:num) <= (f:num->num) (n:num))
              ==> (m:num) <= (SUC:num->num) (n:num)
              ==> (f:num->num) (m:num) <=
                  (f:num->num) ((SUC:num->num) (n:num)) [20]
          proof
            let n be num;
            assume (m:num) <= (n:num)
                   ==> (f:num->num) (m:num) <= (f:num->num) (n:num) [21];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LE; LE_REFL; LT_IMP_LE; LE_TRANS]),3,14,17,21;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (INDUCT_TAC),3,14,17,19,20;
        (!(m:num) (n:num).
             (m:num) <= (n:num)
             ==> (f:num->num) (m:num) <= (f:num->num) (n:num))
        ==> (!(n:num). (f:num->num) (n:num) = (n:num)) [22]
        proof
          assume !(m:num) (n:num).
                     (m:num) <= (n:num)
                     ==> (f:num->num) (m:num) <= (f:num->num) (n:num) [23];
          !(n:num).
              (f:num->num) (n:num) <= (n:num) /\
              (n:num) <= (f:num->num) (n:num) [24]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LT_SUC_LE; NOT_LT; ADD_CLAUSES]),3,14,17,23;
          !(n:num). (f:num->num) (n:num) = (n:num) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM LE_ANTISYM]),3,14,17,23,24;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),3,14,17,23,25;
        !(n:num). (f:num->num) (n:num) = (n:num) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!m n. m <= n ==> f(m) <= f(n)") ASSUME_TAC),3,14,17,18,22;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),3,14,17,26;
      !(n:num). (f:num->num) (n:num) = (n:num) [27]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "!n. f(n) < f(SUC n)") ASSUME_TAC),3,14,15,16;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),3,14,27;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "!m n. m <= n ==> m <= f(n)") ASSUME_TAC),3,12,13;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GT; GSYM ADD1]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The shortest?                                                             *)
(* ------------------------------------------------------------------------- *)

let FORSTER_PUZZLE = Miz3_inline.prove
 (`(!n. f(n + 1) > f(f(n))) ==> !n. f(n) = n`,
  ("@binding:Examples/forster.ml:79:4:FORSTER_PUZZLE:0", {miz|parameter f be num->num;
(!(n:num).
     (f:num->num) ((n:num) + 1) > (f:num->num) ((f:num->num) (n:num)))
==> (!(n:num). (f:num->num) (n:num) = (n:num)) [1]
proof
  (!(n:num).
       (f:num->num) ((f:num->num) (n:num)) <
       (f:num->num) ((SUC:num->num) (n:num)))
  ==> (!(n:num). (f:num->num) (n:num) = (n:num)) [2]
  proof
    assume !(n:num).
               (f:num->num) ((f:num->num) (n:num)) <
               (f:num->num) ((SUC:num->num) (n:num)) [3];
    !(n:num). 0 <= (f:num->num) ((n:num) + 0) [4]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LE_0; ADD_CLAUSES; LE_SUC_LT]),3;
    !(m:num).
        (!(n:num). (m:num) <= (f:num->num) ((n:num) + (m:num)))
        ==> (!(n:num).
                 (SUC:num->num) (m:num) <=
                 (f:num->num) ((n:num) + (SUC:num->num) (m:num))) [5]
    proof
      let m be num;
      assume !(n:num). (m:num) <= (f:num->num) ((n:num) + (m:num)) [6];
      !(n:num).
          (m:num) < (f:num->num) ((SUC:num->num) ((n:num) + (m:num))) [7]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LET_TRANS; SUB_ADD]),3,6;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE_0; ADD_CLAUSES; LE_SUC_LT]),3,6,7;
    !(m:num) (n:num). (m:num) <= (f:num->num) ((n:num) + (m:num)) [8]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),3,4,5;
    (!(m:num) (n:num). (m:num) <= (f:num->num) ((n:num) + (m:num)))
    ==> (!(n:num). (f:num->num) (n:num) = (n:num)) [9]
    proof
      assume !(m:num) (n:num).
                 (m:num) <= (f:num->num) ((n:num) + (m:num)) [10];
      !(n:num).
          (f:num->num) (n:num) < (f:num->num) ((SUC:num->num) (n:num)) [11]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LET_TRANS; LE_TRANS; ADD_CLAUSES]),3,10;
      (!(n:num).
           (f:num->num) (n:num) < (f:num->num) ((SUC:num->num) (n:num)))
      ==> (!(n:num). (f:num->num) (n:num) = (n:num)) [12]
      proof
        assume !(n:num).
                   (f:num->num) (n:num) <
                   (f:num->num) ((SUC:num->num) (n:num)) [13];
        !(n:num). (f:num->num) 0 < (f:num->num) (n:num) ==> 0 < (n:num) [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [LT_LE; LE_0; LTE_TRANS; LE_SUC_LT]),3,10,13;
        !(m:num).
            (!(n:num).
                 (f:num->num) (m:num) < (f:num->num) (n:num)
                 ==> (m:num) < (n:num))
            ==> (!(n:num).
                     (f:num->num) ((SUC:num->num) (m:num)) <
                     (f:num->num) (n:num)
                     ==> (SUC:num->num) (m:num) < (n:num)) [15]
        proof
          let m be num;
          assume !(n:num).
                     (f:num->num) (m:num) < (f:num->num) (n:num)
                     ==> (m:num) < (n:num) [16];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LT_LE; LE_0; LTE_TRANS; LE_SUC_LT]),3,10,13,16;
        !(m:num) (n:num).
            (f:num->num) (m:num) < (f:num->num) (n:num)
            ==> (m:num) < (n:num) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (INDUCT_TAC),3,10,13,14,15;
        (!(m:num) (n:num).
             (f:num->num) (m:num) < (f:num->num) (n:num)
             ==> (m:num) < (n:num))
        ==> (!(n:num). (f:num->num) (n:num) = (n:num)) [18]
        proof
          assume !(m:num) (n:num).
                     (f:num->num) (m:num) < (f:num->num) (n:num)
                     ==> (m:num) < (n:num) [19];
          !(n:num). (f:num->num) (n:num) = (n:num) [20]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LE_ANTISYM; ADD_CLAUSES; LT_SUC_LE]),3,10,13,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),3,10,13,19,20;
        !(n:num). (f:num->num) (n:num) = (n:num) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!m n. f(m) < f(n) ==> m < n") ASSUME_TAC),3,10,13,17,18;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),3,10,13,21;
      !(n:num). (f:num->num) (n:num) = (n:num) [22]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (SUBGOAL_THEN (parse_term "!n. f(n) < f(SUC n)") ASSUME_TAC),3,10,11,12;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),3,10,22;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "!m n. m <= f(n + m)") ASSUME_TAC),3,8,9;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GT; GSYM ADD1]),2;
|miz}));;

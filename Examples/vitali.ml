(* ========================================================================= *)
(* Existence of a (bounded) non-measurable set of reals.                     *)
(* ========================================================================= *)

needs "Multivariate/realanalysis.ml";;

(* ------------------------------------------------------------------------- *)
(* Classic Vitali proof (positive case simplified via Steinhaus's theorem).  *)
(* ------------------------------------------------------------------------- *)

let NON_MEASURABLE_SET = Miz3_inline.prove
 (`?s. real_bounded s /\ ~real_measurable s`,
  ("@binding:Examples/vitali.ml:11:4:NON_MEASURABLE_SET:0", {miz|?(s:real->bool).
    (real_bounded:(real->bool)->bool) (s:real->bool) /\
    ~(real_measurable:(real->bool)->bool) (s:real->bool) [1]
proof
  !(V:real->bool) (canonize:real->real) (equiv:real->real->bool).
      (IMAGE:(real->real)->(real->bool)->real->bool)
      (canonize:real->real)
      {(x:real) | (real_le:real->real->bool) ((real_of_num:num->real)0)
                  (x:real) /\
                  (real_lt:real->real->bool) (x:real)
                  ((real_of_num:num->real)1)} =
      (V:real->bool)
      ==> (\(x:real).
               @(y:real). (equiv:real->real->bool) (x:real) (y:real)) =
          (canonize:real->real)
      ==> (\(x:real) (y:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (x:real) /\
               (real_lt:real->real->bool) (x:real)
               ((real_of_num:num->real)1) /\
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (y:real) /\
               (real_lt:real->real->bool) (y:real)
               ((real_of_num:num->real)1) /\
               (rational:real->bool)
               ((real_sub:real->real->real) (x:real) (y:real))) =
          (equiv:real->real->bool)
      ==> (?(s:real->bool).
               (real_bounded:(real->bool)->bool) (s:real->bool) /\
               ~(real_measurable:(real->bool)->bool) (s:real->bool)) [2]
  proof
    let V be real->bool;
    let canonize be real->real;
    let equiv be real->real->bool;
    assume (IMAGE:(real->real)->(real->bool)->real->bool)
           (canonize:real->real)
           {(x:real) | (real_le:real->real->bool)
                       ((real_of_num:num->real)0)
                       (x:real) /\
                       (real_lt:real->real->bool) (x:real)
                       ((real_of_num:num->real)1)} =
           (V:real->bool) [3];
    assume (\(x:real).
                @(y:real). (equiv:real->real->bool) (x:real) (y:real)) =
           (canonize:real->real) [4];
    assume (\(x:real) (y:real).
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                (x:real) /\
                (real_lt:real->real->bool) (x:real)
                ((real_of_num:num->real)1) /\
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                (y:real) /\
                (real_lt:real->real->bool) (y:real)
                ((real_of_num:num->real)1) /\
                (rational:real->bool)
                ((real_sub:real->real->real) (x:real) (y:real))) =
           (equiv:real->real->bool) [5];
    !(x:real).
    ((real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)1) /\
    (real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)1) /\
    (rational:real->bool) ((real_sub:real->real->real) (x:real) (x:real))) =
    ((real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)1)) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [REAL_SUB_REFL; RATIONAL_NUM; CONJ_ACI]),5,4,3;
    !(x:real).
    (equiv:real->real->bool) (x:real) (x:real) =
    ((real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)1)) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXPAND_TAC "equiv"),5,4,3,6;
    (!(x:real).
    (equiv:real->real->bool) (x:real) (x:real) =
    ((real_le:real->real->bool) ((real_of_num:num->real)0) (x:real) /\
    (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)1)))
    ==> (?(s:real->bool).
    (real_bounded:(real->bool)->bool) (s:real->bool) /\
    ~(real_measurable:(real->bool)->bool) (s:real->bool)) [8]
    proof
      assume !(x:real).
                 (equiv:real->real->bool) (x:real) (x:real) =
                 ((real_le:real->real->bool) ((real_of_num:num->real)0)
                  (x:real) /\
                  (real_lt:real->real->bool) (x:real)
                  ((real_of_num:num->real)1)) [9];
      !(x:real) (y:real).
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (x:real) /\
          (real_lt:real->real->bool) (x:real)
          ((real_of_num:num->real)1) /\
          (real_le:real->real->bool) ((real_of_num:num->real)0)
          (y:real) /\
          (real_lt:real->real->bool) (y:real)
          ((real_of_num:num->real)1) /\
          (rational:real->bool)
          ((real_sub:real->real->real) (x:real) (y:real))
          ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
              (y:real) /\
              (real_lt:real->real->bool) (y:real)
              ((real_of_num:num->real)1) /\
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              (x:real) /\
              (real_lt:real->real->bool) (x:real)
              ((real_of_num:num->real)1) /\
              (rational:real->bool)
              ((real_sub:real->real->real) (y:real) (x:real)) [10]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC [RATIONAL_NEG; REAL_NEG_SUB]),5,4,3,9;
      !(x:real) (y:real).
          (equiv:real->real->bool) (x:real) (y:real)
          ==> (equiv:real->real->bool) (y:real) (x:real) [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),5,4,3,9,10;
      (!(x:real) (y:real).
           (equiv:real->real->bool) (x:real) (y:real)
           ==> (equiv:real->real->bool) (y:real) (x:real))
      ==> (?(s:real->bool).
               (real_bounded:(real->bool)->bool) (s:real->bool) /\
               ~(real_measurable:(real->bool)->bool) (s:real->bool)) [12]
      proof
        assume !(x:real) (y:real).
                   (equiv:real->real->bool) (x:real) (y:real)
                   ==> (equiv:real->real->bool) (y:real) (x:real) [13];
        !(x:real) (y:real) (z:real).
            ((real_le:real->real->bool) ((real_of_num:num->real)0)
             (x:real) /\
             (real_lt:real->real->bool) (x:real)
             ((real_of_num:num->real)1) /\
             (real_le:real->real->bool) ((real_of_num:num->real)0)
             (y:real) /\
             (real_lt:real->real->bool) (y:real)
             ((real_of_num:num->real)1) /\
             (rational:real->bool)
             ((real_sub:real->real->real) (x:real) (y:real))) /\
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            (y:real) /\
            (real_lt:real->real->bool) (y:real)
            ((real_of_num:num->real)1) /\
            (real_le:real->real->bool) ((real_of_num:num->real)0)
            (z:real) /\
            (real_lt:real->real->bool) (z:real)
            ((real_of_num:num->real)1) /\
            (rational:real->bool)
            ((real_sub:real->real->real) (y:real) (z:real))
            ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                (x:real) /\
                (real_lt:real->real->bool) (x:real)
                ((real_of_num:num->real)1) /\
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                (z:real) /\
                (real_lt:real->real->bool) (z:real)
                ((real_of_num:num->real)1) /\
                (rational:real->bool)
                ((real_sub:real->real->real) (x:real) (z:real)) [14]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (MESON_TAC
  [RATIONAL_ADD; REAL_ARITH (parse_term "x - z:real = (x - y) + (y - z)")]),5,4,3,9,13;
        !(x:real) (y:real) (z:real).
            (equiv:real->real->bool) (x:real) (y:real) /\
            (equiv:real->real->bool) (y:real) (z:real)
            ==> (equiv:real->real->bool) (x:real) (z:real) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),5,4,3,9,13,14;
        (!(x:real) (y:real) (z:real).
             (equiv:real->real->bool) (x:real) (y:real) /\
             (equiv:real->real->bool) (y:real) (z:real)
             ==> (equiv:real->real->bool) (x:real) (z:real))
        ==> (?(s:real->bool).
                 (real_bounded:(real->bool)->bool) (s:real->bool) /\
                 ~(real_measurable:(real->bool)->bool) (s:real->bool)) [16]
        proof
          assume !(x:real) (y:real) (z:real).
                     (equiv:real->real->bool) (x:real) (y:real) /\
                     (equiv:real->real->bool) (y:real) (z:real)
                     ==> (equiv:real->real->bool) (x:real) (z:real) [17];
          !(x:real).
              (real_lt:real->real->bool) (x:real)
              ((real_of_num:num->real)1)
              ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                  (x:real)
              ==> (equiv:real->real->bool) (x:real)
                  ((canonize:real->real) (x:real)) [18]
          proof
            let x be real;
            assume (real_lt:real->real->bool) (x:real)
                   ((real_of_num:num->real)1) [19];
            assume (real_le:real->real->bool)
                   ((real_of_num:num->real)0)
                   (x:real) [20];
            (equiv:real->real->bool) (x:real)
            (@(y:real). (equiv:real->real->bool) (x:real) (y:real)) [21]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,9,13,17,20,19;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "canonize"),5,4,3,9,13,17,20,19,21;
          !(x:real).
              (real_le:real->real->bool) ((real_of_num:num->real)0)
              (x:real) /\
              (real_lt:real->real->bool) (x:real)
              ((real_of_num:num->real)1)
              ==> (equiv:real->real->bool) (x:real)
                  ((canonize:real->real) (x:real)) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),5,4,3,9,13,17,18;
          (!(x:real).
               (real_le:real->real->bool) ((real_of_num:num->real)0)
               (x:real) /\
               (real_lt:real->real->bool) (x:real)
               ((real_of_num:num->real)1)
               ==> (equiv:real->real->bool) (x:real)
                   ((canonize:real->real) (x:real)))
          ==> (?(s:real->bool).
                   (real_bounded:(real->bool)->bool) (s:real->bool) /\
                   ~(real_measurable:(real->bool)->bool) (s:real->bool)) [23]
          proof
            assume !(x:real).
                       (real_le:real->real->bool)
                       ((real_of_num:num->real)0)
                       (x:real) /\
                       (real_lt:real->real->bool) (x:real)
                       ((real_of_num:num->real)1)
                       ==> (equiv:real->real->bool) (x:real)
                           ((canonize:real->real) (x:real)) [24];
            !(x:real).
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                (x:real) /\
                (real_lt:real->real->bool) (x:real)
                ((real_of_num:num->real)1)
                ==> (!(x':real).
                         (real_le:real->real->bool)
                         ((real_of_num:num->real)0)
                         (x':real) /\
                         (real_lt:real->real->bool) (x':real)
                         ((real_of_num:num->real)1)
                         ==> (rational:real->bool)
                             ((real_sub:real->real->real)
                              ((canonize:real->real) (x:real))
                             ((canonize:real->real) (x':real)))
                         ==> (canonize:real->real) (x:real) =
                             (canonize:real->real) (x':real)) [25]
            proof
              let x be real;
              (real_lt:real->real->bool) (x:real)
              ((real_of_num:num->real)1)
              ==> (real_le:real->real->bool) ((real_of_num:num->real)0)
                  (x:real)
              ==> (!(x':real).
                       (real_le:real->real->bool)
                       ((real_of_num:num->real)0)
                       (x':real) /\
                       (real_lt:real->real->bool) (x':real)
                       ((real_of_num:num->real)1)
                       ==> (rational:real->bool)
                           ((real_sub:real->real->real)
                            ((canonize:real->real) (x:real))
                           ((canonize:real->real) (x':real)))
                       ==> (canonize:real->real) (x:real) =
                           (canonize:real->real) (x':real)) [26]
              proof
                assume (real_lt:real->real->bool) (x:real)
                       ((real_of_num:num->real)1) [27];
                assume (real_le:real->real->bool)
                       ((real_of_num:num->real)0)
                       (x:real) [28];
                !(y:real).
                    (real_le:real->real->bool)
                    ((real_of_num:num->real)0)
                    (y:real) /\
                    (real_lt:real->real->bool) (y:real)
                    ((real_of_num:num->real)1)
                    ==> (rational:real->bool)
                        ((real_sub:real->real->real)
                         ((canonize:real->real) (x:real))
                        ((canonize:real->real) (y:real)))
                    ==> (canonize:real->real) (x:real) =
                        (canonize:real->real) (y:real) [29]
                proof
                  let y be real;
                  (real_lt:real->real->bool) (y:real)
                  ((real_of_num:num->real)1)
                  ==> (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      (y:real)
                  ==> (rational:real->bool)
                      ((real_sub:real->real->real)
                       ((canonize:real->real) (x:real))
                      ((canonize:real->real) (y:real)))
                  ==> (canonize:real->real) (x:real) =
                      (canonize:real->real) (y:real) [30]
                  proof
                    assume (real_lt:real->real->bool) (y:real)
                           ((real_of_num:num->real)1) [31];
                    assume (real_le:real->real->bool)
                           ((real_of_num:num->real)0)
                           (y:real) [32];
                    (rational:real->bool)
                    ((real_sub:real->real->real)
                     ((canonize:real->real) (x:real))
                    ((canonize:real->real) (y:real)))
                    ==> (canonize:real->real) (x:real) =
                        (canonize:real->real) (y:real) [33]
                    proof
                      assume (rational:real->bool)
                             ((real_sub:real->real->real)
                              ((canonize:real->real) (x:real))
                             ((canonize:real->real) (y:real))) [34];
                      !(z:real).
                          (equiv:real->real->bool) (x:real) (z:real) =
                          (equiv:real->real->bool) (y:real) (z:real) [35]
                      proof
                        let z be real;
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((canonize:real->real) (x:real)) /\
                        (real_lt:real->real->bool)
                        ((canonize:real->real) (x:real))
                        ((real_of_num:num->real)1) /\
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((canonize:real->real) (y:real)) /\
                        (real_lt:real->real->bool)
                        ((canonize:real->real) (y:real))
                        ((real_of_num:num->real)1) /\
                        (rational:real->bool)
                        ((real_sub:real->real->real)
                         ((canonize:real->real) (x:real))
                        ((canonize:real->real) (y:real))) [36]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),5,4,3,9,13,17,24,28,27,32,31,34;
                        (equiv:real->real->bool)
                        ((canonize:real->real) (x:real))
                        ((canonize:real->real) (y:real)) [37]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),5,4,3,9,13,17,24,28,27,32,31,34,36;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN
  (parse_term "equiv ((canonize:real->real) x) (canonize y) :bool")
  (fun th -> then_ (MP_TAC th) (ASM_MESON_TAC []))),5,4,3,9,13,17,24,28,27,32,31,34,37;
                      !(x':real).
                          (equiv:real->real->bool) (x:real) (x':real) =
                          (equiv:real->real->bool) (y:real) (x':real) [38]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "z:real")),5,4,3,9,13,17,24,28,27,32,31,34,35;
                      (\(y:real).
                           (equiv:real->real->bool) (x:real) (y:real)) =
                      (\(y':real).
                           (equiv:real->real->bool) (y:real) (y':real)) [39]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),5,4,3,9,13,17,24,28,27,32,31,34,38;
                      (@(y:real).
                           (equiv:real->real->bool) (x:real) (y:real)) =
                      (@(y':real).
                           (equiv:real->real->bool) (y:real) (y':real)) [40]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),5,4,3,9,13,17,24,28,27,32,31,34,39;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "canonize"),5,4,3,9,13,17,24,28,27,32,31,34,40;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,9,13,17,24,28,27,32,31,33;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,9,13,17,24,28,27,30;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:real")),5,4,3,9,13,17,24,28,27,29;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,9,13,17,24,26;
            !(x:real).
                (x:real) IN
                {(x:real) | (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            (x:real) /\
                            (real_lt:real->real->bool) (x:real)
                            ((real_of_num:num->real)1)}
                ==> (!(x':real).
                         (x':real) IN
                         {(x:real) | (real_le:real->real->bool)
                                     ((real_of_num:num->real)0)
                                     (x:real) /\
                                     (real_lt:real->real->bool)
                                     (x:real)
                                     ((real_of_num:num->real)1)}
                         ==> (rational:real->bool)
                             ((real_sub:real->real->real)
                              ((canonize:real->real) (x:real))
                             ((canonize:real->real) (x':real)))
                         ==> (canonize:real->real) (x:real) =
                             (canonize:real->real) (x':real)) [41]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),5,4,3,9,13,17,24,25;
            !(x:real) (y:real).
                (x:real) IN
                (IMAGE:(real->real)->(real->bool)->real->bool)
                (canonize:real->real)
                {(x:real) | (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            (x:real) /\
                            (real_lt:real->real->bool) (x:real)
                            ((real_of_num:num->real)1)} /\
                (y:real) IN
                (IMAGE:(real->real)->(real->bool)->real->bool)
                (canonize:real->real)
                {(x:real) | (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            (x:real) /\
                            (real_lt:real->real->bool) (x:real)
                            ((real_of_num:num->real)1)} /\
                (rational:real->bool)
                ((real_sub:real->real->real) (x:real) (y:real))
                ==> (x:real) = (y:real) [42]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE]),5,4,3,9,13,17,24,41;
            !(x:real) (y:real).
                (x:real) IN (V:real->bool) /\
                (y:real) IN (V:real->bool) /\
                (rational:real->bool)
                ((real_sub:real->real->real) (x:real) (y:real))
                ==> (x:real) = (y:real) [43]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "V"),5,4,3,9,13,17,24,42;
            (!(x:real) (y:real).
                 (x:real) IN (V:real->bool) /\
                 (y:real) IN (V:real->bool) /\
                 (rational:real->bool)
                 ((real_sub:real->real->real) (x:real) (y:real))
                 ==> (x:real) = (y:real))
            ==> (?(s:real->bool).
                     (real_bounded:(real->bool)->bool) (s:real->bool) /\
                     ~(real_measurable:(real->bool)->bool)
                      (s:real->bool)) [44]
            proof
              assume !(x:real) (y:real).
                         (x:real) IN (V:real->bool) /\
                         (y:real) IN (V:real->bool) /\
                         (rational:real->bool)
                         ((real_sub:real->real->real) (x:real)
                         (y:real))
                         ==> (x:real) = (y:real) [45];
              !(x:real).
                  (x:real) IN (V:real->bool)
                  ==> (real_le:real->real->bool)
                      ((real_of_num:num->real)0)
                      (x:real) /\
                      (real_le:real->real->bool) (x:real)
                      ((real_of_num:num->real)1) [46]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC [REAL_LT_IMP_LE]),5,4,3,9,13,17,24,45;
              (real_bounded:(real->bool)->bool)
              ((closed_real_interval:(real#real)list->real->bool)
              [(real_of_num:num->real)0,(real_of_num:num->real)1]) /\
              (V:real->bool) SUBSET
              (closed_real_interval:(real#real)list->real->bool)
              [(real_of_num:num->real)0,(real_of_num:num->real)1] [47]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_BOUNDED_REAL_INTERVAL; SUBSET; IN_REAL_INTERVAL]),5,4,3,9,13,17,24,45,46;
              ?(t:real->bool).
                  (real_bounded:(real->bool)->bool) (t:real->bool) /\
                  (V:real->bool) SUBSET (t:real->bool) [48]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "real_interval[&0,&1]")),5,4,3,9,13,17,24,45,47;
              (real_bounded:(real->bool)->bool) (V:real->bool) [49]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC REAL_BOUNDED_SUBSET),5,4,3,9,13,17,24,45,48;
              (real_measurable:(real->bool)->bool) (V:real->bool)
              ==> (F:bool) [50]
              proof
                assume (real_measurable:(real->bool)->bool)
                       (V:real->bool) [51];
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_measure:(real->bool)->real) (V:real->bool))
                ==> ~((V:real->bool) has_real_measure
                      (real_measure:(real->bool)->real) (V:real->bool)) [52]
                proof
                  assume (real_lt:real->real->bool)
                         ((real_of_num:num->real)0)
                         ((real_measure:(real->bool)->real)
                         (V:real->bool)) [53];
                  !(d:real).
                      (real_lt:real->real->bool)
                      ((real_of_num:num->real)0)
                      (d:real)
                      ==> (open_real_interval:real#real->real->bool)
                          ((real_neg:real->real) (d:real),(d:real)) SUBSET
                          {(real_sub:real->real->real) (x:real)
                           (y:real) | (x:real) IN (V:real->bool) /\
                                      (y:real) IN (V:real->bool)}
                      ==> (F:bool) [54]
                  proof
                    let d be real;
                    assume (real_lt:real->real->bool)
                           ((real_of_num:num->real)0)
                           (d:real) [55];
                    !(q:real).
                        (rational:real->bool) (q:real) /\
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (q:real)
                        ((real_div:real->real->real) (d:real)
                        ((real_of_num:num->real)2))))
                        ((real_div:real->real->real) (d:real)
                        ((real_of_num:num->real)2))
                        ==> ~((open_real_interval:real#real->real->bool)
                              ((real_neg:real->real) (d:real),(d:real)) SUBSET
                              {(real_sub:real->real->real) (x:real)
                               (y:real) | (x:real) IN (V:real->bool) /\
                                          (y:real) IN (V:real->bool)}) [56]
                    proof
                      let q be real;
                      (real_lt:real->real->bool)
                      ((real_abs:real->real)
                      ((real_sub:real->real->real) (q:real)
                      ((real_div:real->real->real) (d:real)
                      ((real_of_num:num->real)2))))
                      ((real_div:real->real->real) (d:real)
                      ((real_of_num:num->real)2))
                      ==> (rational:real->bool) (q:real)
                      ==> ~((open_real_interval:real#real->real->bool)
                            ((real_neg:real->real) (d:real),(d:real)) SUBSET
                            {(real_sub:real->real->real) (x:real)
                             (y:real) | (x:real) IN (V:real->bool) /\
                                        (y:real) IN (V:real->bool)}) [57]
                      proof
                        assume (real_lt:real->real->bool)
                               ((real_abs:real->real)
                               ((real_sub:real->real->real) (q:real)
                               ((real_div:real->real->real) (d:real)
                               ((real_of_num:num->real)2))))
                               ((real_div:real->real->real) (d:real)
                               ((real_of_num:num->real)2)) [58];
                        assume (rational:real->bool) (q:real) [59];
                        (real_lt:real->real->bool)
                        ((real_neg:real->real) (d:real))
                        (q:real) /\
                        (real_lt:real->real->bool) (q:real) (d:real) [60]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),5,4,3,9,13,17,24,45,51,53,55,59,58;
                        (q:real) = (real_of_num:num->real)0
                        ==> ~(?(x':real) (y:real).
                                  ((x':real) IN (V:real->bool) /\
                                   (y:real) IN (V:real->bool)) /\
                                  (q:real) =
                                  (real_sub:real->real->real) (x':real)
                                  (y:real)) [61]
                        proof
                          assume (q:real) = (real_of_num:num->real)0 [62];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),5,4,3,9,13,17,24,45,51,53,55,59,58,62;
                        ~((q:real) = (real_of_num:num->real)0)
                        ==> ~(?(x':real) (y:real).
                                  ((x':real) IN (V:real->bool) /\
                                   (y:real) IN (V:real->bool)) /\
                                  (q:real) =
                                  (real_sub:real->real->real) (x':real)
                                  (y:real)) [63]
                        proof
                          assume ~((q:real) = (real_of_num:num->real)0) [64];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_SUB_0]),5,4,3,9,13,17,24,45,51,53,55,59,58,64;
                        ~(?(x':real) (y:real).
                              ((x':real) IN (V:real->bool) /\
                               (y:real) IN (V:real->bool)) /\
                              (q:real) =
                              (real_sub:real->real->real) (x':real)
                              (y:real)) [65]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "q = &0")),5,4,3,9,13,17,24,45,51,53,55,59,58,61,63;
                        ((real_lt:real->real->bool)
                         ((real_neg:real->real) (d:real))
                         (q:real) /\
                         (real_lt:real->real->bool) (q:real) (d:real)) /\
                        ~(?(x':real) (y:real).
                              ((x':real) IN (V:real->bool) /\
                               (y:real) IN (V:real->bool)) /\
                              (q:real) =
                              (real_sub:real->real->real) (x':real)
                              (y:real)) [66]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,9,13,17,24,45,51,53,55,59,58,60,65;
                        ((real_lt:real->real->bool)
                         ((real_neg:real->real) (d:real))
                         (q:real) /\
                         (real_lt:real->real->bool) (q:real) (d:real)
                         ==> (?(x':real) (y:real).
                                  ((x':real) IN (V:real->bool) /\
                                   (y:real) IN (V:real->bool)) /\
                                  (q:real) =
                                  (real_sub:real->real->real) (x':real)
                                  (y:real)))
                        ==> (F:bool) [67]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP]),5,4,3,9,13,17,24,45,51,53,55,59,58,66;
                        ~(!(x:real).
                              (real_lt:real->real->bool)
                              ((real_neg:real->real) (d:real))
                              (x:real) /\
                              (real_lt:real->real->bool) (x:real)
                              (d:real)
                              ==> (?(x':real) (y:real).
                                       ((x':real) IN (V:real->bool) /\
                                        (y:real) IN (V:real->bool)) /\
                                       (x:real) =
                                       (real_sub:real->real->real)
                                       (x':real)
                                       (y:real))) [68]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "q:real")))),5,4,3,9,13,17,24,45,51,53,55,59,58,67;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM]),5,4,3,9,13,17,24,45,51,53,55,59,58,68;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,9,13,17,24,45,51,53,55,57;
                    !(r:real).
                        (rational:real->bool) (r:real) /\
                        (real_lt:real->real->bool)
                        ((real_abs:real->real)
                        ((real_sub:real->real->real) (r:real)
                        ((real_div:real->real->real) (d:real)
                        ((real_of_num:num->real)2))))
                        ((real_div:real->real->real) (d:real)
                        ((real_of_num:num->real)2))
                        ==> ~((open_real_interval:real#real->real->bool)
                              ((real_neg:real->real) (d:real),(d:real)) SUBSET
                              {(real_sub:real->real->real) (x:real)
                               (y:real) | (x:real) IN (V:real->bool) /\
                                          (y:real) IN (V:real->bool)}) [69]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:real")),5,4,3,9,13,17,24,45,51,53,55,56;
                    ((real_lt:real->real->bool)
                     ((real_of_num:num->real)0)
                     ((real_div:real->real->real) (d:real)
                     ((real_of_num:num->real)2))
                     ==> (?(r:real).
                              (rational:real->bool) (r:real) /\
                              (real_lt:real->real->bool)
                              ((real_abs:real->real)
                              ((real_sub:real->real->real) (r:real)
                              ((real_div:real->real->real) (d:real)
                              ((real_of_num:num->real)2))))
                              ((real_div:real->real->real) (d:real)
                              ((real_of_num:num->real)2))))
                    ==> (open_real_interval:real#real->real->bool)
                        ((real_neg:real->real) (d:real),(d:real)) SUBSET
                        {(real_sub:real->real->real) (x:real) (y:real) | 
                        (x:real) IN (V:real->bool) /\
                        (y:real) IN (V:real->bool)}
                    ==> (F:bool) [70]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_HALF; LEFT_IMP_EXISTS_THM]),5,4,3,9,13,17,24,45,51,53,55,69;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "d / &2"; parse_term "d / &2"] RATIONAL_APPROXIMATION)),5,4,3,9,13,17,24,45,51,53,55,70;
                  ~(?(d:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        (d:real) /\
                        (open_real_interval:real#real->real->bool)
                        ((real_neg:real->real) (d:real),(d:real)) SUBSET
                        {(real_sub:real->real->real) (x:real) (y:real) | 
                        (x:real) IN (V:real->bool) /\
                        (y:real) IN (V:real->bool)}) [71]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "d:real") (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),5,4,3,9,13,17,24,45,51,53,54;
                  (?(d:real).
                       (real_lt:real->real->bool)
                       ((real_of_num:num->real)0)
                       (d:real) /\
                       (open_real_interval:real#real->real->bool)
                       ((real_neg:real->real) (d:real),(d:real)) SUBSET
                       {(real_sub:real->real->real) (x:real) (y:real) | 
                       (x:real) IN (V:real->bool) /\
                       (y:real) IN (V:real->bool)})
                  ==> ~((V:real->bool) has_real_measure
                        (real_measure:(real->bool)->real)
                        (V:real->bool)) [72]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "~p ==> p ==> q"))),5,4,3,9,13,17,24,45,51,53,71;
                  ((real_measurable:(real->bool)->bool) (V:real->bool) /\
                   (real_lt:real->real->bool)
                   ((real_of_num:num->real)0)
                   ((real_measure:(real->bool)->real) (V:real->bool))
                   ==> (?(d:real).
                            (real_lt:real->real->bool)
                            ((real_of_num:num->real)0)
                            (d:real) /\
                            (open_real_interval:real#real->real->bool)
                            ((real_neg:real->real) (d:real),(d:real)) SUBSET
                            {(real_sub:real->real->real) (x:real)
                             (y:real) | (x:real) IN (V:real->bool) /\
                                        (y:real) IN (V:real->bool)}))
                  ==> ~((V:real->bool) has_real_measure
                        (real_measure:(real->bool)->real)
                        (V:real->bool)) [73]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,9,13,17,24,45,51,53,72;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "V:real->bool") REAL_STEINHAUS)),5,4,3,9,13,17,24,45,51,53,73;
                (real_negligible:(real->bool)->bool) (V:real->bool)
                ==> (F:bool) [74]
                proof
                  assume (real_negligible:(real->bool)->bool)
                         (V:real->bool) [75];
                  ~(!(x:real). ~(rational:real->bool) (x:real)) [76]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [RATIONAL_NUM]),5,4,3,9,13,17,24,45,51,75;
                  ~((rational:real->bool) = {}) [77]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; EMPTY]),5,4,3,9,13,17,24,45,51,75,76;
                  (COUNTABLE:(real->bool)->bool) (rational:real->bool) /\
                  ~((rational:real->bool) = {}) [78]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [COUNTABLE_RATIONAL]),5,4,3,9,13,17,24,45,51,75,77;
                  ?(r:num->real).
                      (rational:real->bool) =
                      (IMAGE:(num->real)->(num->bool)->real->bool)
                      (r:num->real)
                      (:num) [79]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC COUNTABLE_AS_IMAGE),5,4,3,9,13,17,24,45,51,75,78;
                  !(r:num->real).
                      (rational:real->bool) =
                      (IMAGE:(num->real)->(num->bool)->real->bool)
                      (r:num->real)
                      (:num)
                      ==> (F:bool) [80]
                  proof
                    let r be num->real;
                    assume (rational:real->bool) =
                           (IMAGE:(num->real)->(num->bool)->real->bool)
                           (r:num->real)
                           (:num) [81];
                    !(n:num).
                        (real_negligible:(real->bool)->bool)
                        ((\(n:num).
                              (IMAGE:(real->real)->(real->bool)->real->bool)
                              (\(x:real).
                                   (real_add:real->real->real)
                                   ((r:num->real) (n:num))
                                   (x:real))
                              (V:real->bool))
                        (n:num)) [82]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [REAL_NEGLIGIBLE_TRANSLATION])),5,4,3,9,13,17,24,45,51,75,81;
                    ~((real_max:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)1)
                      ((real_of_num:num->real)0))
                      ((real_of_num:num->real)0) =
                      (real_of_num:num->real)0) [83]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,3,9,13,17,24,45,51,75,81;
                    ~(real_negligible:(real->bool)->bool)
                     ((open_real_interval:real#real->real->bool)
                     ((real_of_num:num->real)0,
                      (real_of_num:num->real)1)) [84] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [GSYM REAL_MEASURABLE_REAL_MEASURE_EQ_0;
  REAL_MEASURABLE_REAL_INTERVAL;
  REAL_MEASURE_REAL_INTERVAL]),5,4,3,9,13,17,24,45,51,75,81,83;
                    !(x:real).
                        (real_lt:real->real->bool)
                        ((real_of_num:num->real)0)
                        (x:real) /\
                        (real_lt:real->real->bool) (x:real)
                        ((real_of_num:num->real)1)
                        ==> (x:real) IN
                            (UNIONS:((real->bool)->bool)->real->bool)
                            {(IMAGE:(real->real)->(real->bool)->real->bool)
                             (\(x:real).
                                  (real_add:real->real->real)
                                  ((r:num->real) (n:num))
                                  (x:real))
                             (V:real->bool) | (n:num) IN (:num)} [85]
                    proof
                      let x be real;
                      (real_lt:real->real->bool) (x:real)
                      ((real_of_num:num->real)1)
                      ==> (real_lt:real->real->bool)
                          ((real_of_num:num->real)0)
                          (x:real)
                      ==> (x:real) IN
                          (UNIONS:((real->bool)->bool)->real->bool)
                          {(IMAGE:(real->real)->(real->bool)->real->bool)
                           (\(x:real).
                                (real_add:real->real->real)
                                ((r:num->real) (n:num))
                                (x:real))
                           (V:real->bool) | (n:num) IN (:num)} [86]
                      proof
                        assume (real_lt:real->real->bool) (x:real)
                               ((real_of_num:num->real)1) [87];
                        assume (real_lt:real->real->bool)
                               ((real_of_num:num->real)0)
                               (x:real) [88];
                        (equiv:real->real->bool) (x:real)
                        ((canonize:real->real) (x:real)) [89]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_LT_IMP_LE]),5,4,3,9,13,17,24,45,51,75,81,88,87;
                        (real_lt:real->real->bool)
                        ((canonize:real->real) (x:real))
                        ((real_of_num:num->real)1)
                        ==> (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            ((canonize:real->real) (x:real))
                        ==> (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            (x:real)
                        ==> (IMAGE:(num->real)->(num->bool)->real->bool)
                            (r:num->real)
                            (:num)
                            ((real_sub:real->real->real) (x:real)
                            ((canonize:real->real) (x:real)))
                        ==> (x:real) IN
                            (UNIONS:((real->bool)->bool)->real->bool)
                            {(IMAGE:(real->real)->(real->bool)->real->bool)
                             (\(x:real).
                                  (real_add:real->real->real)
                                  ((r:num->real) (n:num))
                                  (x:real))
                             (V:real->bool) | (n:num) IN (:num)} [90]
                        proof
                          assume (real_lt:real->real->bool)
                                 ((canonize:real->real) (x:real))
                                 ((real_of_num:num->real)1) [91];
                          assume (real_le:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 ((canonize:real->real) (x:real)) [92];
                          assume (real_le:real->real->bool)
                                 ((real_of_num:num->real)0)
                                 (x:real) [93];
                          !(n:num).
                              (r:num->real) (n:num) =
                              (real_sub:real->real->real) (x:real)
                              ((canonize:real->real) (x:real))
                              ==> (x:real) IN
                                  (UNIONS:((real->bool)->bool)->real->bool)
                                  {(IMAGE:(real->real)->(real->bool)->real->bool)
                                   (\(x:real).
                                        (real_add:real->real->real)
                                        ((r:num->real) (n:num))
                                        (x:real))
                                   (V:real->bool) | (n:num) | (T:bool)} [94]
                          proof
                            let n be num;
                            assume (r:num->real) (n:num) =
                                   (real_sub:real->real->real) (x:real)
                                   ((canonize:real->real) (x:real)) [95];
                            (x:real) =
                            (real_add:real->real->real)
                            ((real_sub:real->real->real) (x:real)
                            ((canonize:real->real) (x:real)))
                            ((canonize:real->real) (x:real)) [96]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),5,4,3,9,13,17,24,45,51,75,81,88,87,93,92,91,95;
                            (real_le:real->real->bool)
                            ((real_of_num:num->real)0)
                            (x:real) /\
                            (real_lt:real->real->bool) (x:real)
                            ((real_of_num:num->real)1) [97]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),5,4,3,9,13,17,24,45,51,75,81,88,87,93,92,91,95;
                            (x:real) IN
                            {(x:real) | (real_le:real->real->bool)
                                        ((real_of_num:num->real)0)
                                        (x:real) /\
                                        (real_lt:real->real->bool)
                                        (x:real)
                                        ((real_of_num:num->real)1)} [98]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),5,4,3,9,13,17,24,45,51,75,81,88,87,93,92,91,95,97;
                            (canonize:real->real) (x:real) IN
                            (IMAGE:(real->real)->(real->bool)->real->bool)
                            (canonize:real->real)
                            {(x:real) | (real_le:real->real->bool)
                                        ((real_of_num:num->real)0)
                                        (x:real) /\
                                        (real_lt:real->real->bool)
                                        (x:real)
                                        ((real_of_num:num->real)1)} [99]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FUN_IN_IMAGE),5,4,3,9,13,17,24,45,51,75,81,88,87,93,92,91,95,98;
                            (canonize:real->real) (x:real) IN
                            (V:real->bool) [100]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "V"),5,4,3,9,13,17,24,45,51,75,81,88,87,93,92,91,95,99;
                            (x:real) =
                            (real_add:real->real->real)
                            ((real_sub:real->real->real) (x:real)
                            ((canonize:real->real) (x:real)))
                            ((canonize:real->real) (x:real)) /\
                            (canonize:real->real) (x:real) IN
                            (V:real->bool) [101]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,9,13,17,24,45,51,75,81,88,87,93,92,91,95,96,100;
                            (x:real) =
                            (real_add:real->real->real)
                            ((r:num->real) (n:num))
                            ((canonize:real->real) (x:real)) /\
                            (canonize:real->real) (x:real) IN
                            (V:real->bool) [102]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,9,13,17,24,45,51,75,81,88,87,93,92,91,95,101;
                            ?(x':num) (x'':real).
                                (x:real) =
                                (real_add:real->real->real)
                                ((r:num->real) (x':num))
                                (x'':real) /\
                                (x'':real) IN (V:real->bool) [103]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "n:num"; parse_term "(canonize:real->real) x"]),5,4,3,9,13,17,24,45,51,75,81,88,87,93,92,91,95,102;
                            (x:real) IN
                            {(y:real) | ?(x:num).
                                            (x:num) IN
                                            {(n:num) | (T:bool)} /\
                                            (y:real) IN
                                            (IMAGE:(real->real)->(real->bool)->real->bool)
                                            (\(x':real).
                                                 (real_add:real->real->real)
                                                 ((r:num->real)
                                                 (x:num))
                                                 (x':real))
                                            (V:real->bool)} [104]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; IN_IMAGE]),5,4,3,9,13,17,24,45,51,75,81,88,87,93,92,91,95,103;
                            (x:real) IN
                            (UNIONS:((real->bool)->bool)->real->bool)
                            ((IMAGE:(num->real->bool)->(num->bool)->(real->bool)->bool)
                             (\(n:num).
                                  (IMAGE:(real->real)->(real->bool)->real->bool)
                                  (\(x:real).
                                       (real_add:real->real->real)
                                       ((r:num->real) (n:num))
                                       (x:real))
                                  (V:real->bool))
                            {(n:num) | (T:bool)}) [105]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNIONS_IMAGE]),5,4,3,9,13,17,24,45,51,75,81,88,87,93,92,91,95,104;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SIMPLE_IMAGE_GEN]),5,4,3,9,13,17,24,45,51,75,81,88,87,93,92,91,95,105;
                          (?(x':num).
                               (real_sub:real->real->real) (x:real)
                               ((canonize:real->real) (x:real)) =
                               (r:num->real) (x':num))
                          ==> (x:real) IN
                              (UNIONS:((real->bool)->bool)->real->bool)
                              {(IMAGE:(real->real)->(real->bool)->real->bool)
                               (\(x:real).
                                    (real_add:real->real->real)
                                    ((r:num->real) (n:num))
                                    (x:real))
                               (V:real->bool) | (n:num) | (T:bool)} [106]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "n:num") ((o) ASSUME_TAC SYM))),5,4,3,9,13,17,24,45,51,75,81,88,87,93,92,91,94;
                          (real_sub:real->real->real) (x:real)
                          ((canonize:real->real) (x:real)) IN
                          (IMAGE:(num->real)->(num->bool)->real->bool)
                          (r:num->real)
                          (:num)
                          ==> (x:real) IN
                              (UNIONS:((real->bool)->bool)->real->bool)
                              {(IMAGE:(real->real)->(real->bool)->real->bool)
                               (\(x:real).
                                    (real_add:real->real->real)
                                    ((r:num->real) (n:num))
                                    (x:real))
                               (V:real->bool) | (n:num) IN (:num)} [107]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_IMAGE; IN_ELIM_THM; IN_UNIV]),5,4,3,9,13,17,24,45,51,75,81,88,87,93,92,91,106;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [GSYM IN]),5,4,3,9,13,17,24,45,51,75,81,88,87,93,92,91,107;
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (x:real) /\
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((canonize:real->real) (x:real)) /\
                        (real_lt:real->real->bool)
                        ((canonize:real->real) (x:real))
                        ((real_of_num:num->real)1) /\
                        (IMAGE:(num->real)->(num->bool)->real->bool)
                        (r:num->real)
                        (:num)
                        ((real_sub:real->real->real) (x:real)
                        ((canonize:real->real) (x:real)))
                        ==> (x:real) IN
                            (UNIONS:((real->bool)->bool)->real->bool)
                            {(IMAGE:(real->real)->(real->bool)->real->bool)
                             (\(x:real).
                                  (real_add:real->real->real)
                                  ((r:num->real) (n:num))
                                  (x:real))
                             (V:real->bool) | (n:num) IN (:num)} [108]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),5,4,3,9,13,17,24,45,51,75,81,88,87,90;
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        (x:real) /\
                        (real_lt:real->real->bool) (x:real)
                        ((real_of_num:num->real)1) /\
                        (real_le:real->real->bool)
                        ((real_of_num:num->real)0)
                        ((canonize:real->real) (x:real)) /\
                        (real_lt:real->real->bool)
                        ((canonize:real->real) (x:real))
                        ((real_of_num:num->real)1) /\
                        (rational:real->bool)
                        ((real_sub:real->real->real) (x:real)
                        ((canonize:real->real) (x:real)))
                        ==> (x:real) IN
                            (UNIONS:((real->bool)->bool)->real->bool)
                            {(IMAGE:(real->real)->(real->bool)->real->bool)
                             (\(x:real).
                                  (real_add:real->real->real)
                                  ((r:num->real) (n:num))
                                  (x:real))
                             (V:real->bool) | (n:num) IN (:num)} [109]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,9,13,17,24,45,51,75,81,88,87,108;
                        (equiv:real->real->bool) (x:real)
                        ((canonize:real->real) (x:real))
                        ==> (x:real) IN
                            (UNIONS:((real->bool)->bool)->real->bool)
                            {(IMAGE:(real->real)->(real->bool)->real->bool)
                             (\(x:real).
                                  (real_add:real->real->real)
                                  ((r:num->real) (n:num))
                                  (x:real))
                             (V:real->bool) | (n:num) IN (:num)} [110]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "equiv"),5,4,3,9,13,17,24,45,51,75,81,88,87,109;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(equiv:real->real->bool) x (canonize x)") MP_TAC),5,4,3,9,13,17,24,45,51,75,81,88,87,89,110;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,9,13,17,24,45,51,75,81,86;
                    (open_real_interval:real#real->real->bool)
                    ((real_of_num:num->real)0,(real_of_num:num->real)1) SUBSET
                    (UNIONS:((real->bool)->bool)->real->bool)
                    {(IMAGE:(real->real)->(real->bool)->real->bool)
                     (\(x:real).
                          (real_add:real->real->real)
                          ((r:num->real) (n:num))
                          (x:real))
                     (V:real->bool) | (n:num) IN (:num)} [111]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET; IN_REAL_INTERVAL]),5,4,3,9,13,17,24,45,51,75,81,85;
                    (real_negligible:(real->bool)->bool)
                    ((UNIONS:((real->bool)->bool)->real->bool)
                    {(IMAGE:(real->real)->(real->bool)->real->bool)
                     (\(x:real).
                          (real_add:real->real->real)
                          ((r:num->real) (n:num))
                          (x:real))
                     (V:real->bool) | (n:num) IN (:num)})
                    ==> (real_negligible:(real->bool)->bool)
                        ((open_real_interval:real#real->real->bool)
                        ((real_of_num:num->real)0,
                         (real_of_num:num->real)1)) [112]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (REWRITE_RULE [IMP_CONJ_ALT] REAL_NEGLIGIBLE_SUBSET)),5,4,3,9,13,17,24,45,51,75,81,111;
                    ~(real_negligible:(real->bool)->bool)
                     ((open_real_interval:real#real->real->bool)
                     ((real_of_num:num->real)0,
                      (real_of_num:num->real)1))
                    ==> (real_negligible:(real->bool)->bool)
                        ((UNIONS:((real->bool)->bool)->real->bool)
                        {(\(n:num).
                              (IMAGE:(real->real)->(real->bool)->real->bool)
                              (\(x:real).
                                   (real_add:real->real->real)
                                   ((r:num->real) (n:num))
                                   (x:real))
                              (V:real->bool))
                         (n:num) | (n:num) IN (:num)})
                    ==> (F:bool) [113]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONTRAPOS_THM])),5,4,3,9,13,17,24,45,51,75,81,112;
                    (real_negligible:(real->bool)->bool)
                    ((UNIONS:((real->bool)->bool)->real->bool)
                    {(\(n:num).
                          (IMAGE:(real->real)->(real->bool)->real->bool)
                          (\(x:real).
                               (real_add:real->real->real)
                               ((r:num->real) (n:num))
                               (x:real))
                          (V:real->bool))
                     (n:num) | (n:num) IN (:num)})
                    ==> (F:bool) [114]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(real_negligible(real_interval(&0,&1)))") MP_TAC)),5,4,3,9,13,17,24,45,51,75,81,84,113;
                    ((!(n:num).
                          (real_negligible:(real->bool)->bool)
                          ((\(n:num).
                                (IMAGE:(real->real)->(real->bool)->real->bool)
                                (\(x:real).
                                     (real_add:real->real->real)
                                     ((r:num->real) (n:num))
                                     (x:real))
                                (V:real->bool))
                          (n:num)))
                     ==> (real_negligible:(real->bool)->bool)
                         ((UNIONS:((real->bool)->bool)->real->bool)
                         {(\(n:num).
                               (IMAGE:(real->real)->(real->bool)->real->bool)
                               (\(x:real).
                                    (real_add:real->real->real)
                                    ((r:num->real) (n:num))
                                    (x:real))
                               (V:real->bool))
                          (n:num) | (n:num) IN (:num)}))
                    ==> (F:bool) [115]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC)),5,4,3,9,13,17,24,45,51,75,81,82,114;
                  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPEC (parse_term "\\n. IMAGE (\\x. (r:num->real) n + x) V")
     REAL_NEGLIGIBLE_COUNTABLE_UNIONS)),5,4,3,9,13,17,24,45,51,75,81,115;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?r. rational = IMAGE r (:num)") STRIP_ASSUME_TAC),5,4,3,9,13,17,24,45,51,75,79,80;
                ~(real_negligible:(real->bool)->bool) (V:real->bool) [116]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,9,13,17,24,45,51,74;
                ~((V:real->bool) has_real_measure
                  (real_of_num:num->real)0) [117]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HAS_REAL_MEASURE_0]),5,4,3,9,13,17,24,45,51,116;
                (real_lt:real->real->bool) ((real_of_num:num->real)0)
                ((real_measure:(real->bool)->real) (V:real->bool)) \/
                (real_measure:(real->bool)->real) (V:real->bool) =
                (real_of_num:num->real)0
                ==> ~((V:real->bool) has_real_measure
                      (real_measure:(real->bool)->real) (V:real->bool)) [118]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN2 ASSUME_TAC SUBST1_TAC)),5,4,3,9,13,17,24,45,51,52,117;
                (real_le:real->real->bool) ((real_of_num:num->real)0)
                ((real_measure:(real->bool)->real) (V:real->bool))
                ==> (V:real->bool) has_real_measure
                    (real_measure:(real->bool)->real) (V:real->bool)
                ==> (F:bool) [119]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "&0 <= x <=> &0 < x \\/ x = &0")]),5,4,3,9,13,17,24,45,51,118;
                (V:real->bool) has_real_measure
                (real_measure:(real->bool)->real) (V:real->bool)
                ==> (F:bool) [120]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP REAL_MEASURE_POS_LE))),5,4,3,9,13,17,24,45,51,119;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [HAS_REAL_MEASURE_MEASURE]))),5,4,3,9,13,17,24,45,51,120;
              ~(real_measurable:(real->bool)->bool) (V:real->bool) [121]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),5,4,3,9,13,17,24,45,50;
              (real_bounded:(real->bool)->bool) (V:real->bool) /\
              ~(real_measurable:(real->bool)->bool) (V:real->bool) [122]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,9,13,17,24,45,49,121;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "V:real->bool")),5,4,3,9,13,17,24,45,122;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!x y. x IN V /\\ y IN V /\\ rational(x - y) ==> x = y")
  ASSUME_TAC),5,4,3,9,13,17,24,43,44;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!x. &0 <= x /\\ x < &1 ==> (equiv:real->real->bool) x (canonize x)")
  ASSUME_TAC),5,4,3,9,13,17,22,23;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!x y z:real. equiv x y /\\ equiv y z ==> equiv x z")
  ASSUME_TAC),5,4,3,9,13,15,16;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!x y:real. equiv x y ==> equiv y x") ASSUME_TAC),5,4,3,9,11,12;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!x. equiv x x <=> &0 <= x /\\ x < &1") ASSUME_TAC),5,4,3,7,8;
qed
  by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY ABBREV_TAC
  [parse_term
     "equiv = \\x y. &0 <= x /\\ x < &1 /\\ &0 <= y /\\ y < &1 /\\ rational(x - y)";
  parse_term "(canonize:real->real) = \\x. @y. equiv x y";
  parse_term "V = IMAGE (canonize:real->real) {x | &0 <= x /\\ x < &1}"]),2;
|miz}));;

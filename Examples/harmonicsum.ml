(* ========================================================================= *)
(* Nice little result that harmonic sum never gives an integer.              *)
(* ========================================================================= *)

needs "Library/prime.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;

(* ------------------------------------------------------------------------- *)
(* In any contiguous range, index (order) of 2 has a strict maximum.         *)
(* ------------------------------------------------------------------------- *)

let NUMSEG_MAXIMAL_INDEX_2 = Miz3_inline.prove
 (`!m n. 1 <= m /\ m <= n
         ==> ?k. k IN m..n /\
                 !l. l IN m..n /\ ~(l = k) ==> index 2 l < index 2 k`,
  ("@binding:Examples/harmonicsum.ml:13:4:NUMSEG_MAXIMAL_INDEX_2:0", {miz|!(m:num) (n:num).
    1 <= (m:num) /\ (m:num) <= (n:num)
    ==> (?(k:num).
             (k:num) IN (m:num)..(n:num) /\
             (!(l:num).
                  (l:num) IN (m:num)..(n:num) /\ ~((l:num) = (k:num))
                  ==> (index:num->num->num) 2 (l:num) <
                      (index:num->num->num) 2 (k:num))) [1]
proof
  !(m:num) (n:num).
      (m:num) <= (n:num)
      ==> 1 <= (m:num)
      ==> (?(k:num).
               (k:num) IN (m:num)..(n:num) /\
               (!(l:num).
                    (l:num) IN (m:num)..(n:num) /\ ~((l:num) = (k:num))
                    ==> (index:num->num->num) 2 (l:num) <
                        (index:num->num->num) 2 (k:num))) [2]
  proof
    let m n be num;
    assume (m:num) <= (n:num) [3];
    assume 1 <= (m:num) [4];
    ?(M:num).
        !(x:num).
            (m:num) <= (x:num) /\ (x:num) <= (n:num)
            ==> (index:num->num->num) 2 (x:num) <= (M:num) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC [INDEX_TRIVIAL_BOUND; LE_TRANS]),4,3;
    !(k:num).
        ((m:num) <= (k:num) /\ (k:num) <= (n:num)) /\
        (!(x':num).
             (m:num) <= (x':num) /\ (x':num) <= (n:num)
             ==> (index:num->num->num) 2 (x':num) <=
                 (index:num->num->num) 2 (k:num))
        ==> ((m:num) <= (k:num) /\ (k:num) <= (n:num)) /\
            (!(l:num).
                 ((m:num) <= (l:num) /\ (l:num) <= (n:num)) /\
                 ~((l:num) = (k:num))
                 ==> (index:num->num->num) 2 (l:num) <
                     (index:num->num->num) 2 (k:num)) [6]
    proof
      let k be num;
      (!(x':num).
           (m:num) <= (x':num) /\ (x':num) <= (n:num)
           ==> (index:num->num->num) 2 (x':num) <=
               (index:num->num->num) 2 (k:num))
      ==> (k:num) <= (n:num)
      ==> (m:num) <= (k:num)
      ==> ((m:num) <= (k:num) /\ (k:num) <= (n:num)) /\
          (!(l:num).
               ((m:num) <= (l:num) /\ (l:num) <= (n:num)) /\
               ~((l:num) = (k:num))
               ==> (index:num->num->num) 2 (l:num) <
                   (index:num->num->num) 2 (k:num)) [7]
      proof
        assume !(x':num).
                   (m:num) <= (x':num) /\ (x':num) <= (n:num)
                   ==> (index:num->num->num) 2 (x':num) <=
                       (index:num->num->num) 2 (k:num) [8];
        assume (k:num) <= (n:num) [9];
        assume (m:num) <= (k:num) [10];
        !(l:num).
            ((m:num) <= (l:num) /\ (l:num) <= (n:num)) /\
            ~((l:num) = (k:num))
            ==> ~((index:num->num->num) 2 (l:num) =
                  (index:num->num->num) 2 (k:num)) [11]
        proof
          let l be num;
          ~((l:num) = (k:num))
          ==> (l:num) <= (n:num)
          ==> (m:num) <= (l:num)
          ==> ~((index:num->num->num) 2 (l:num) =
                (index:num->num->num) 2 (k:num)) [12]
          proof
            assume ~((l:num) = (k:num)) [13];
            assume (l:num) <= (n:num) [14];
            assume (m:num) <= (l:num) [15];
            (k:num) = 0
            ==> (!(m:num).
                     2 EXP (index:num->num->num) 2 (k:num) * (m:num) =
                     (k:num) /\
                     ((k:num) = 0 \/ (ODD:num->bool) (m:num))
                     ==> (!(m:num).
                              2 EXP (index:num->num->num) 2 (l:num) *
                              (m:num) =
                              (l:num) /\
                              ((l:num) = 0 \/ (ODD:num->bool) (m:num))
                              ==> ~((index:num->num->num) 2 (l:num) =
                                    (index:num->num->num) 2 (k:num)))) [16]
            proof
              assume (k:num) = 0 [17];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,3,10,9,8,15,14,13,17;
            ~((k:num) = 0)
            ==> (!(m:num).
                     2 EXP (index:num->num->num) 2 (k:num) * (m:num) =
                     (k:num) /\
                     ((k:num) = 0 \/ (ODD:num->bool) (m:num))
                     ==> (!(m:num).
                              2 EXP (index:num->num->num) 2 (l:num) *
                              (m:num) =
                              (l:num) /\
                              ((l:num) = 0 \/ (ODD:num->bool) (m:num))
                              ==> ~((index:num->num->num) 2 (l:num) =
                                    (index:num->num->num) 2 (k:num)))) [18]
            proof
              assume ~((k:num) = 0) [19];
              (l:num) = 0
              ==> (!(m:num).
                       2 EXP (index:num->num->num) 2 (k:num) * (m:num) =
                       (k:num) /\
                       (ODD:num->bool) (m:num)
                       ==> (!(m:num).
                                2 EXP (index:num->num->num) 2 (l:num) *
                                (m:num) =
                                (l:num) /\
                                ((l:num) = 0 \/
                                 (ODD:num->bool) (m:num))
                                ==> ~((index:num->num->num) 2 (l:num) =
                                      (index:num->num->num) 2 (k:num)))) [20]
              proof
                assume (l:num) = 0 [21];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,3,10,9,8,15,14,13,19,21;
              ~((l:num) = 0)
              ==> (!(m:num).
                       2 EXP (index:num->num->num) 2 (k:num) * (m:num) =
                       (k:num) /\
                       (ODD:num->bool) (m:num)
                       ==> (!(m:num).
                                2 EXP (index:num->num->num) 2 (l:num) *
                                (m:num) =
                                (l:num) /\
                                ((l:num) = 0 \/
                                 (ODD:num->bool) (m:num))
                                ==> ~((index:num->num->num) 2 (l:num) =
                                      (index:num->num->num) 2 (k:num)))) [22]
              proof
                assume ~((l:num) = 0) [23];
                !(p:num).
                    2 EXP (index:num->num->num) 2 (k:num) * (p:num) =
                    (k:num) /\
                    (ODD:num->bool) (p:num)
                    ==> (!(m:num).
                             2 EXP (index:num->num->num) 2 (l:num) *
                             (m:num) =
                             (l:num) /\
                             (ODD:num->bool) (m:num)
                             ==> ~((index:num->num->num) 2 (l:num) =
                                   (index:num->num->num) 2 (k:num))) [24]
                proof
                  let p be num;
                  (ODD:num->bool) (p:num)
                  ==> 2 EXP (index:num->num->num) 2 (k:num) * (p:num) =
                      (k:num)
                  ==> (!(m:num).
                           2 EXP (index:num->num->num) 2 (l:num) *
                           (m:num) =
                           (l:num) /\
                           (ODD:num->bool) (m:num)
                           ==> ~((index:num->num->num) 2 (l:num) =
                                 (index:num->num->num) 2 (k:num))) [25]
                  proof
                    assume (ODD:num->bool) (p:num) [26];
                    assume 2 EXP (index:num->num->num) 2 (k:num) *
                           (p:num) =
                           (k:num) [27];
                    !(q:num).
                        2 EXP (index:num->num->num) 2 (l:num) * (q:num) =
                        (l:num) /\
                        (ODD:num->bool) (q:num)
                        ==> ~((index:num->num->num) 2 (l:num) =
                              (index:num->num->num) 2 (k:num)) [28]
                    proof
                      let q be num;
                      (ODD:num->bool) (q:num)
                      ==> 2 EXP (index:num->num->num) 2 (l:num) *
                          (q:num) =
                          (l:num)
                      ==> ~((index:num->num->num) 2 (l:num) =
                            (index:num->num->num) 2 (k:num)) [29]
                      proof
                        assume (ODD:num->bool) (q:num) [30];
                        assume 2 EXP (index:num->num->num) 2 (l:num) *
                               (q:num) =
                               (l:num) [31];
                        (ODD:num->bool) (q:num)
                        ==> 2 EXP (index:num->num->num) 2 (k:num) *
                            (q:num) =
                            (l:num)
                        ==> (F:bool) [32]
                        proof
                          assume (ODD:num->bool) (q:num) [33];
                          assume 2 EXP (index:num->num->num) 2 (k:num) *
                                 (q:num) =
                                 (l:num) [34];
                          (q:num) < (p:num) ==> (F:bool) [35]
                          proof
                            assume (q:num) < (p:num) [36];
                            2 EXP (index:num->num->num) 2 (k:num) = 0 \/
                            (q:num) + 1 <= (p:num) [37]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,3,10,9,15,14,13,19,23,27,26,34,33,36;
                            (m:num) <=
                            2 EXP (index:num->num->num) 2 (k:num) *
                            (q:num) /\
                            (2 EXP (index:num->num->num) 2 (k:num) = 0 \/
                             (q:num) + 1 <= (p:num)) /\
                            2 EXP (index:num->num->num) 2 (k:num) *
                            (p:num) <=
                            (n:num) [38]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,10,9,15,14,13,19,23,27,26,34,33,36,37;
                            (m:num) <=
                            2 EXP (index:num->num->num) 2 (k:num) *
                            (q:num) /\
                            2 EXP (index:num->num->num) 2 (k:num) *
                            ((q:num) + 1) <=
                            2 EXP (index:num->num->num) 2 (k:num) *
                            (p:num) /\
                            2 EXP (index:num->num->num) 2 (k:num) *
                            (p:num) <=
                            (n:num) [39]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_MULT_LCANCEL]),4,3,10,9,15,14,13,19,23,27,26,34,33,36,38;
                            ?(p:num).
                                (m:num) <=
                                2 EXP (index:num->num->num) 2 (k:num) *
                                (q:num) /\
                                2 EXP (index:num->num->num) 2 (k:num) *
                                ((q:num) + 1) <=
                                2 EXP (index:num->num->num) 2 (k:num) *
                                (p:num) /\
                                2 EXP (index:num->num->num) 2 (k:num) *
                                (p:num) <=
                                (n:num) [40]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p:num")),4,3,10,9,15,14,13,19,23,27,26,34,33,36,39;
                            (m:num) <=
                            2 EXP (index:num->num->num) 2 (k:num) *
                            ((q:num) + 1) /\
                            2 EXP (index:num->num->num) 2 (k:num) *
                            ((q:num) + 1) <=
                            (n:num) [41]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term
        "!p. m <= e * q /\\ e * (q + 1) <= e * p /\\ e * p <= n\n         ==> m <= e * (q + 1) /\\ e * (q + 1) <= n"))),4,3,10,9,15,14,13,19,23,27,26,34,33,36,40;
                            ((m:num) <=
                             2 EXP (index:num->num->num) 2 (k:num) *
                             ((q:num) + 1) /\
                             2 EXP (index:num->num->num) 2 (k:num) *
                             ((q:num) + 1) <=
                             (n:num)) /\
                            ~((q:num) + 1 = 0 \/
                              2 = 1 \/
                              ~(num_divides:num->num->bool) 2
                               ((q:num) + 1)) [42]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ADD_EQ_0; ARITH; DIVIDES_2; EVEN_ADD; NOT_EVEN]),4,3,10,9,15,14,13,19,23,27,26,34,33,36,41;
                            ((m:num) <=
                             2 EXP (index:num->num->num) 2 (k:num) *
                             ((q:num) + 1) /\
                             2 EXP (index:num->num->num) 2 (k:num) *
                             ((q:num) + 1) <=
                             (n:num)) /\
                            ~((index:num->num->num) 2 (k:num) * 1 +
                              (index:num->num->num) 2 ((q:num) + 1) <=
                              (index:num->num->num) 2 (k:num)) [43]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "n * 1 + k <= n <=> k = 0"); INDEX_EQ_0]),4,3,10,9,15,14,13,19,23,27,26,34,33,36,42;
                            ((m:num) <=
                             2 EXP (index:num->num->num) 2 (k:num) *
                             ((q:num) + 1) /\
                             2 EXP (index:num->num->num) 2 (k:num) *
                             ((q:num) + 1) <=
                             (n:num)
                             ==> (index:num->num->num) 2
                                 (2 EXP (index:num->num->num) 2 (k:num) *
                                  ((q:num) + 1)) <=
                                 (index:num->num->num) 2 (k:num))
                            ==> (F:bool) [44] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [INDEX_MUL;
  PRIME_2;
  EXP_EQ_0;
  ADD_EQ_0;
  ARITH;
  NOT_IMP;
  INDEX_EXP;
  INDEX_REFL]),4,3,10,9,15,14,13,19,23,27,26,34,33,36,43;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "2 EXP index 2 k * (q + 1)")))),4,3,10,9,8,15,14,13,19,23,27,26,34,33,36,44;
                          ~((q:num) < (p:num)) [45]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,3,10,9,8,15,14,13,19,23,27,26,34,33,35;
                          2 EXP (index:num->num->num) 2 (k:num) *
                          (q:num) <
                          2 EXP (index:num->num->num) 2 (k:num) *
                          (p:num)
                          ==> (F:bool) [46]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LT_MULT_LCANCEL; EXP_EQ_0; ARITH_EQ]),4,3,10,9,8,15,14,13,19,23,27,26,34,33,45;
                          (l:num) < (k:num) ==> (F:bool) [47]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["k"; "l"]),4,3,10,9,8,15,14,13,19,23,27,26,34,33,46;
                          (p:num) < (q:num) ==> (F:bool) [48]
                          proof
                            assume (p:num) < (q:num) [49];
                            2 EXP (index:num->num->num) 2 (k:num) = 0 \/
                            (p:num) + 1 <= (q:num) [50]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),4,3,10,9,15,14,13,19,23,27,26,34,33,49;
                            (m:num) <=
                            2 EXP (index:num->num->num) 2 (k:num) *
                            (p:num) /\
                            (2 EXP (index:num->num->num) 2 (k:num) = 0 \/
                             (p:num) + 1 <= (q:num)) /\
                            2 EXP (index:num->num->num) 2 (k:num) *
                            (q:num) <=
                            (n:num) [51]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,10,9,15,14,13,19,23,27,26,34,33,49,50;
                            (m:num) <=
                            2 EXP (index:num->num->num) 2 (k:num) *
                            (p:num) /\
                            2 EXP (index:num->num->num) 2 (k:num) *
                            ((p:num) + 1) <=
                            2 EXP (index:num->num->num) 2 (k:num) *
                            (q:num) /\
                            2 EXP (index:num->num->num) 2 (k:num) *
                            (q:num) <=
                            (n:num) [52]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_MULT_LCANCEL]),4,3,10,9,15,14,13,19,23,27,26,34,33,49,51;
                            ?(p':num).
                                (m:num) <=
                                2 EXP (index:num->num->num) 2 (k:num) *
                                (p:num) /\
                                2 EXP (index:num->num->num) 2 (k:num) *
                                ((p:num) + 1) <=
                                2 EXP (index:num->num->num) 2 (k:num) *
                                (p':num) /\
                                2 EXP (index:num->num->num) 2 (k:num) *
                                (p':num) <=
                                (n:num) [53]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "q:num")),4,3,10,9,15,14,13,19,23,27,26,34,33,49,52;
                            (m:num) <=
                            2 EXP (index:num->num->num) 2 (k:num) *
                            ((p:num) + 1) /\
                            2 EXP (index:num->num->num) 2 (k:num) *
                            ((p:num) + 1) <=
                            (n:num) [54]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (ARITH_RULE
     (parse_term
        "!p. m <= e * q /\\ e * (q + 1) <= e * p /\\ e * p <= n\n         ==> m <= e * (q + 1) /\\ e * (q + 1) <= n"))),4,3,10,9,15,14,13,19,23,27,26,34,33,49,53;
                            ((m:num) <=
                             2 EXP (index:num->num->num) 2 (k:num) *
                             ((p:num) + 1) /\
                             2 EXP (index:num->num->num) 2 (k:num) *
                             ((p:num) + 1) <=
                             (n:num)) /\
                            ~((p:num) + 1 = 0 \/
                              2 = 1 \/
                              ~(num_divides:num->num->bool) 2
                               ((p:num) + 1)) [55]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ADD_EQ_0; ARITH; DIVIDES_2; EVEN_ADD; NOT_EVEN]),4,3,10,9,15,14,13,19,23,27,26,34,33,49,54;
                            ((m:num) <=
                             2 EXP (index:num->num->num) 2 (k:num) *
                             ((p:num) + 1) /\
                             2 EXP (index:num->num->num) 2 (k:num) *
                             ((p:num) + 1) <=
                             (n:num)) /\
                            ~((index:num->num->num) 2 (k:num) * 1 +
                              (index:num->num->num) 2 ((p:num) + 1) <=
                              (index:num->num->num) 2 (k:num)) [56]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "n * 1 + k <= n <=> k = 0"); INDEX_EQ_0]),4,3,10,9,15,14,13,19,23,27,26,34,33,49,55;
                            ((m:num) <=
                             2 EXP (index:num->num->num) 2 (k:num) *
                             ((p:num) + 1) /\
                             2 EXP (index:num->num->num) 2 (k:num) *
                             ((p:num) + 1) <=
                             (n:num)
                             ==> (index:num->num->num) 2
                                 (2 EXP (index:num->num->num) 2 (k:num) *
                                  ((p:num) + 1)) <=
                                 (index:num->num->num) 2 (k:num))
                            ==> (F:bool) [57] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [INDEX_MUL;
  PRIME_2;
  EXP_EQ_0;
  ADD_EQ_0;
  ARITH;
  NOT_IMP;
  INDEX_EXP;
  INDEX_REFL]),4,3,10,9,15,14,13,19,23,27,26,34,33,49,56;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "2 EXP index 2 k * (p + 1)")))),4,3,10,9,8,15,14,13,19,23,27,26,34,33,49,57;
                          ~((p:num) < (q:num)) [58]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),4,3,10,9,8,15,14,13,19,23,27,26,34,33,48;
                          2 EXP (index:num->num->num) 2 (k:num) *
                          (p:num) <
                          2 EXP (index:num->num->num) 2 (k:num) *
                          (q:num)
                          ==> (F:bool) [59]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LT_MULT_LCANCEL; EXP_EQ_0; ARITH_EQ]),4,3,10,9,8,15,14,13,19,23,27,26,34,33,58;
                          (k:num) < (l:num) ==> (F:bool) [60]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXPAND_TAC ["k"; "l"]),4,3,10,9,8,15,14,13,19,23,27,26,34,33,59;
                          ~((l:num) < (k:num) \/ (k:num) < (l:num)) [61]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),4,3,10,9,8,15,14,13,19,23,27,26,34,33,47,60;
                          (~((l:num) = (k:num))
                           ==> (l:num) < (k:num) \/ (k:num) < (l:num))
                          ==> (F:bool) [62]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,10,9,8,15,14,13,19,23,27,26,34,33,61;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ARITH_RULE (parse_term "~(l:num = k) ==> l < k \\/ k < l"))),4,3,10,9,8,15,14,13,19,23,27,26,34,33,62;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST_ALL_TAC),4,3,10,9,8,15,14,13,19,23,27,26,31,30,32;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,3,10,9,8,15,14,13,19,23,27,26,29;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:num")),4,3,10,9,8,15,14,13,19,23,27,26,28;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),4,3,10,9,8,15,14,13,19,23,25;
                !(m:num).
                    2 EXP (index:num->num->num) 2 (k:num) * (m:num) =
                    (k:num) /\
                    (ODD:num->bool) (m:num)
                    ==> (!(m:num).
                             2 EXP (index:num->num->num) 2 (l:num) *
                             (m:num) =
                             (l:num) /\
                             (ODD:num->bool) (m:num)
                             ==> ~((index:num->num->num) 2 (l:num) =
                                   (index:num->num->num) 2 (k:num))) [63]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "p:num")),4,3,10,9,8,15,14,13,19,23,24;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,10,9,8,15,14,13,19,23,63;
              !(m:num).
                  2 EXP (index:num->num->num) 2 (k:num) * (m:num) =
                  (k:num) /\
                  (ODD:num->bool) (m:num)
                  ==> (!(m:num).
                           2 EXP (index:num->num->num) 2 (l:num) *
                           (m:num) =
                           (l:num) /\
                           ((l:num) = 0 \/ (ODD:num->bool) (m:num))
                           ==> ~((index:num->num->num) 2 (l:num) =
                                 (index:num->num->num) 2 (k:num))) [64]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "l = 0")),4,3,10,9,8,15,14,13,19,20,22;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,10,9,8,15,14,13,19,64;
            !(m:num).
                2 EXP (index:num->num->num) 2 (k:num) * (m:num) =
                (k:num) /\
                ((k:num) = 0 \/ (ODD:num->bool) (m:num))
                ==> (!(m:num).
                         2 EXP (index:num->num->num) 2 (l:num) *
                         (m:num) =
                         (l:num) /\
                         ((l:num) = 0 \/ (ODD:num->bool) (m:num))
                         ==> ~((index:num->num->num) 2 (l:num) =
                               (index:num->num->num) 2 (k:num))) [65]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "k = 0")),4,3,10,9,8,15,14,13,16,18;
            ((prime:num->bool) 2
             ==> (?(m:num).
                      2 EXP (index:num->num->num) 2 (k:num) * (m:num) =
                      (k:num) /\
                      ((k:num) = 0 \/
                       (num_coprime:num#num->bool) (2,(m:num)))))
            ==> ((prime:num->bool) 2
                 ==> (?(m:num).
                          2 EXP (index:num->num->num) 2 (l:num) *
                          (m:num) =
                          (l:num) /\
                          ((l:num) = 0 \/
                           (num_coprime:num#num->bool) (2,(m:num)))))
            ==> ~((index:num->num->num) 2 (l:num) =
                  (index:num->num->num) 2 (k:num)) [66]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRIME_2; LEFT_IMP_EXISTS_THM; COPRIME_2]),4,3,10,9,8,15,14,13,65;
            ((prime:num->bool) 2
             ==> (?(m:num).
                      2 EXP (index:num->num->num) 2 (l:num) * (m:num) =
                      (l:num) /\
                      ((l:num) = 0 \/
                       (num_coprime:num#num->bool) (2,(m:num)))))
            ==> ~((index:num->num->num) 2 (l:num) =
                  (index:num->num->num) 2 (k:num)) [67]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "k:num"; parse_term "2"] INDEX_DECOMPOSITION_PRIME)),4,3,10,9,8,15,14,13,66;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (SPECL [parse_term "l:num"; parse_term "2"] INDEX_DECOMPOSITION_PRIME)),4,3,10,9,8,15,14,13,67;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),4,3,10,9,8,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LT_LE]),4,3,10,9,8,11;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,3,7;
    (?(x:num).
         ((m:num) <= (x:num) /\ (x:num) <= (n:num)) /\
         (!(x':num).
              (m:num) <= (x':num) /\ (x':num) <= (n:num)
              ==> (index:num->num->num) 2 (x':num) <=
                  (index:num->num->num) 2 (x:num)))
    ==> (?(k:num).
             ((m:num) <= (k:num) /\ (k:num) <= (n:num)) /\
             (!(l:num).
                  ((m:num) <= (l:num) /\ (l:num) <= (n:num)) /\
                  ~((l:num) = (k:num))
                  ==> (index:num->num->num) 2 (l:num) <
                      (index:num->num->num) 2 (k:num))) [68]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,3,6;
    (?(M:num).
         !(x:num).
             (m:num) <= (x:num) /\ (x:num) <= (n:num)
             ==> (index:num->num->num) 2 (x:num) <= (M:num)) /\
    ((?(x:num).
          ((m:num) <= (x:num) /\ (x:num) <= (n:num)) /\
          (!(x':num).
               (m:num) <= (x':num) /\ (x':num) <= (n:num)
               ==> (index:num->num->num) 2 (x':num) <=
                   (index:num->num->num) 2 (x:num)))
     ==> (?(k:num).
              ((m:num) <= (k:num) /\ (k:num) <= (n:num)) /\
              (!(l:num).
                   ((m:num) <= (l:num) /\ (l:num) <= (n:num)) /\
                   ~((l:num) = (k:num))
                   ==> (index:num->num->num) 2 (l:num) <
                       (index:num->num->num) 2 (k:num)))) [69]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,5,68;
    (?(M:num).
         !(x:num).
             (m:num) <= (x:num) /\ (x:num) <= (n:num)
             ==> (index:num->num->num) 2 (x:num) <= (M:num)) =
    (?(x:num).
         ((m:num) <= (x:num) /\ (x:num) <= (n:num)) /\
         (!(x':num).
              (m:num) <= (x':num) /\ (x':num) <= (n:num)
              ==> (index:num->num->num) 2 (x':num) <=
                  (index:num->num->num) 2 (x:num)))
    ==> (?(k:num).
             ((m:num) <= (k:num) /\ (k:num) <= (n:num)) /\
             (!(l:num).
                  ((m:num) <= (l:num) /\ (l:num) <= (n:num)) /\
                  ~((l:num) = (k:num))
                  ==> (index:num->num->num) 2 (l:num) <
                      (index:num->num->num) 2 (k:num))) [70]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "p /\\ (q ==> r) ==> (p <=> q) ==> r"))),4,3,69;
    ((?(x:num).
          (x:num) IN
          (IMAGE:(num->num)->(num->bool)->num->bool)
          ((index:num->num->num) 2)
          ((m:num)..(n:num))) /\
     (?(M:num).
          !(x:num).
              (m:num) <= (x:num) /\ (x:num) <= (n:num)
              ==> (index:num->num->num) 2 (x:num) <= (M:num))) =
    (?(x:num).
         ((m:num) <= (x:num) /\ (x:num) <= (n:num)) /\
         (!(x':num).
              (m:num) <= (x':num) /\ (x':num) <= (n:num)
              ==> (index:num->num->num) 2 (x':num) <=
                  (index:num->num->num) 2 (x:num)))
    ==> (?(k:num).
             ((m:num) <= (k:num) /\ (k:num) <= (n:num)) /\
             (!(l:num).
                  ((m:num) <= (l:num) /\ (l:num) <= (n:num)) /\
                  ~((l:num) = (k:num))
                  ==> (index:num->num->num) 2 (l:num) <
                      (index:num->num->num) 2 (k:num))) [71]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [MEMBER_NOT_EMPTY; IMAGE_EQ_EMPTY; NUMSEG_EMPTY; NOT_LT]),4,3,70;
    ((?(x:num).
          (\(x:num).
               (x:num) IN
               (IMAGE:(num->num)->(num->bool)->num->bool)
               ((index:num->num->num) 2)
               ((m:num)..(n:num)))
          (x:num)) /\
     (?(M:num).
          !(x:num).
              (\(x:num).
                   (x:num) IN
                   (IMAGE:(num->num)->(num->bool)->num->bool)
                   ((index:num->num->num) 2)
                   ((m:num)..(n:num)))
              (x:num)
              ==> (x:num) <= (M:num))) =
    (?(m':num).
         (\(x:num).
              (x:num) IN
              (IMAGE:(num->num)->(num->bool)->num->bool)
              ((index:num->num->num) 2)
              ((m:num)..(n:num)))
         (m':num) /\
         (!(x:num).
              (\(x:num).
                   (x:num) IN
                   (IMAGE:(num->num)->(num->bool)->num->bool)
                   ((index:num->num->num) 2)
                   ((m:num)..(n:num)))
              (x:num)
              ==> (x:num) <= (m':num)))
    ==> (?(k:num).
             (k:num) IN (m:num)..(n:num) /\
             (!(l:num).
                  (l:num) IN (m:num)..(n:num) /\ ~((l:num) = (k:num))
                  ==> (index:num->num->num) 2 (l:num) <
                      (index:num->num->num) 2 (k:num))) [72]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FORALL_IN_IMAGE; EXISTS_IN_IMAGE; IN_NUMSEG])),4,3,71;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (ISPEC (parse_term "\\x. x IN IMAGE (index 2) (m..n)") num_MAX)),4,3,72;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence the result.                                                         *)
(* ------------------------------------------------------------------------- *)

let NONINTEGER_HARMONIC = Miz3_inline.prove
 (`!m n. 1 <= m /\ 1 < n /\ m <= n ==> ~(integer (sum(m..n) (\k. inv(&k))))`,
  ("@binding:Examples/harmonicsum.ml:53:4:NONINTEGER_HARMONIC:0", {miz|!(m:num) (n:num).
    1 <= (m:num) /\ 1 < (n:num) /\ (m:num) <= (n:num)
    ==> ~(integer:real->bool)
         ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
         (\(k:num).
              (real_inv:real->real) ((real_of_num:num->real)(k:num)))) [1]
proof
  let m n be num;
  (m:num) <= (n:num)
  ==> 1 < (n:num)
  ==> 1 <= (m:num)
  ==> ~(integer:real->bool)
       ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
       (\(k:num).
            (real_inv:real->real) ((real_of_num:num->real)(k:num)))) [2]
  proof
    assume (m:num) <= (n:num) [3];
    assume 1 < (n:num) [4];
    assume 1 <= (m:num) [5];
    (n:num) = (m:num)
    ==> ~(integer:real->bool)
         ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
         (\(k:num).
              (real_inv:real->real) ((real_of_num:num->real)(k:num)))) [6]
    proof
      assume (n:num) = (m:num) [7];
      ~((m:num) = 0 \/ (m:num) = 1) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),5,4,3,7;
      ~(integer:real->bool)
       ((real_inv:real->real) ((real_of_num:num->real)(m:num))) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC
  [REAL_ARITH (parse_term "inv x = &1 / x"); INTEGER_DIV; DIVIDES_ONE]),5,4,3,7,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUM_SING_NUMSEG]),5,4,3,7,9;
    ~((n:num) = (m:num))
    ==> ~(integer:real->bool)
         ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
         (\(k:num).
              (real_inv:real->real) ((real_of_num:num->real)(k:num)))) [10]
    proof
      assume ~((n:num) = (m:num)) [11];
      ~(?(x:num).
            ((m:num) <= (x:num) /\ (x:num) <= (n:num)) /\ (x:num) = 0) [12]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_ARITH_TAC),5,4,3,11;
      !(k:num).
          (!(l:num).
               ((m:num) <= (l:num) /\ (l:num) <= (n:num)) /\
               ~((l:num) = (k:num))
               ==> (index:num->num->num) 2 (l:num) <
                   (index:num->num->num) 2 (k:num))
          ==> (k:num) <= (n:num)
          ==> (m:num) <= (k:num)
          ==> ~(num_divides:num->num->bool)
               ((nproduct:(num->bool)->(num->num)->num)
                ((m:num)..(n:num))
               (\(i:num). (i:num)))
               ((nsum:(num->bool)->(num->num)->num) ((m:num)..(n:num))
               (\(k:num).
                    (nproduct:(num->bool)->(num->num)->num)
                    (((m:num)..(n:num)) DELETE (k:num))
                    (\(i:num). (i:num)))) [13]
      proof
        let k be num;
        assume !(l:num).
                   ((m:num) <= (l:num) /\ (l:num) <= (n:num)) /\
                   ~((l:num) = (k:num))
                   ==> (index:num->num->num) 2 (l:num) <
                       (index:num->num->num) 2 (k:num) [14];
        assume (k:num) <= (n:num) [15];
        assume (m:num) <= (k:num) [16];
        !(i:num).
            (index:num->num->num) 2
            ((nproduct:(num->bool)->(num->num)->num)
             (((m:num)..(n:num)) DELETE (k:num))
            (\(j:num). (j:num))) =
            (i:num)
            ==> ~(num_divides:num->num->bool)
                 ((nproduct:(num->bool)->(num->num)->num)
                  ((m:num)..(n:num))
                 (\(i:num). (i:num)))
                 ((nproduct:(num->bool)->(num->num)->num)
                  (((m:num)..(n:num)) DELETE (k:num))
                  (\(j:num). (j:num)) +
                  (nsum:(num->bool)->(num->num)->num)
                  (((m:num)..(n:num)) DELETE (k:num))
                  (\(i:num).
                       (nproduct:(num->bool)->(num->num)->num)
                       (((m:num)..(n:num)) DELETE (i:num))
                       (\(j:num). (j:num)))) [17]
        proof
          let i be num;
          assume (index:num->num->num) 2
                 ((nproduct:(num->bool)->(num->num)->num)
                  (((m:num)..(n:num)) DELETE (k:num))
                 (\(j:num). (j:num))) =
                 (i:num) [18];
          ~((k:num) = 0) /\
          ~(?(x:num).
                (((m:num) <= (x:num) /\ (x:num) <= (n:num)) /\
                 ~((x:num) = (k:num))) /\
                (x:num) = 0) [19]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,4,3,11,16,15,14,18;
          (((m:num) <= (n:num) /\ (n:num) <= (n:num)) /\
           ~((n:num) = (k:num))
           ==> (index:num->num->num) 2 (n:num) <
               (index:num->num->num) 2 (k:num))
          ==> (((m:num) <= (m:num) /\ (m:num) <= (n:num)) /\
               ~((m:num) = (k:num))
               ==> (index:num->num->num) 2 (m:num) <
                   (index:num->num->num) 2 (k:num))
          ==> (i:num) + 1 <= (index:num->num->num) 2 (k:num) + (i:num) [20]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,4,3,11,16,15,18;
          (i:num) + 1 <= (index:num->num->num) 2 (k:num) + (i:num) [21] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (fun th ->
     then_ (MP_TAC (SPEC (parse_term "m:num") th))
       (MP_TAC (SPEC (parse_term "n:num") th)))),5,4,3,11,16,15,14,18,20;
          (index:num->num->num) 2 (k:num) + (i:num) =
          (index:num->num->num) 2
          ((nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
          (\(i:num). (i:num)))
          ==> (i:num) + 1 <=
              (index:num->num->num) 2
              ((nproduct:(num->bool)->(num->num)->num)
               ((m:num)..(n:num))
              (\(i:num). (i:num))) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),5,4,3,11,16,15,14,18,21;
          (~((k:num) = 0) /\
           ~(?(x:num).
                 (((m:num) <= (x:num) /\ (x:num) <= (n:num)) /\
                  ~((x:num) = (k:num))) /\
                 (x:num) = 0)
           ==> (index:num->num->num) 2 (k:num) + (i:num) =
               (index:num->num->num) 2
               ((nproduct:(num->bool)->(num->num)->num)
                ((m:num)..(n:num))
               (\(i:num). (i:num))))
          ==> (i:num) + 1 <=
              (index:num->num->num) 2
              ((nproduct:(num->bool)->(num->num)->num)
               ((m:num)..(n:num))
              (\(i:num). (i:num))) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,3,11,16,15,14,18,19,22;
          (~((k:num) = 0) /\
           ~(?(x:num).
                 (x:num) IN ((m:num)..(n:num)) DELETE (k:num) /\
                 (x:num) = 0)
           ==> (index:num->num->num) 2 (k:num) + (i:num) =
               (index:num->num->num) 2
               ((nproduct:(num->bool)->(num->num)->num)
                ((m:num)..(n:num))
               (\(i:num). (i:num))))
          ==> (i:num) + 1 <=
              (index:num->num->num) 2
              ((nproduct:(num->bool)->(num->num)->num)
               ((m:num)..(n:num))
              (\(i:num). (i:num))) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DELETE; IN_NUMSEG]),5,4,3,11,16,15,14,18,23;
          ((prime:num->bool) 2 /\
           ~((k:num) = 0) /\
           ~((nproduct:(num->bool)->(num->num)->num)
             (((m:num)..(n:num)) DELETE (k:num))
             (\(i:num). (i:num)) =
             0)
           ==> (index:num->num->num) 2 (k:num) + (i:num) =
               (index:num->num->num) 2
               ((nproduct:(num->bool)->(num->num)->num)
                ((m:num)..(n:num))
               (\(i:num). (i:num))))
          ==> (i:num) + 1 <=
              (index:num->num->num) 2
              ((nproduct:(num->bool)->(num->num)->num)
               ((m:num)..(n:num))
              (\(i:num). (i:num))) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [NPRODUCT_EQ_0; FINITE_NUMSEG; FINITE_DELETE; PRIME_2]),5,4,3,11,16,15,14,18,24;
          (index:num->num->num) 2
          ((k:num) *
           (nproduct:(num->bool)->(num->num)->num)
           (((m:num)..(n:num)) DELETE (k:num))
           (\(i:num). (i:num))) =
          (index:num->num->num) 2
          ((nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
          (\(i:num). (i:num)))
          ==> (i:num) + 1 <=
              (index:num->num->num) 2
              ((nproduct:(num->bool)->(num->num)->num)
               ((m:num)..(n:num))
              (\(i:num). (i:num))) [26]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (IMP_REWRITE_TAC [INDEX_MUL]),5,4,3,11,16,15,14,18,25;
          (k:num) *
          (nproduct:(num->bool)->(num->num)->num)
          (((m:num)..(n:num)) DELETE (k:num))
          (\(i:num). (i:num)) =
          (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
          (\(i:num). (i:num))
          ==> (i:num) + 1 <=
              (index:num->num->num) 2
              ((nproduct:(num->bool)->(num->num)->num)
               ((m:num)..(n:num))
              (\(i:num). (i:num))) [27]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (AP_TERM (parse_term "index 2")))),5,4,3,11,16,15,14,18,26;
          ((FINITE:(num->bool)->bool) ((m:num)..(n:num)) /\
           (k:num) IN (m:num)..(n:num)
           ==> (\(i:num). (i:num)) (k:num) *
               (nproduct:(num->bool)->(num->num)->num)
               (((m:num)..(n:num)) DELETE (k:num))
               (\(i:num). (i:num)) =
               (nproduct:(num->bool)->(num->num)->num)
               ((m:num)..(n:num))
               (\(i:num). (i:num)))
          ==> (i:num) + 1 <=
              (index:num->num->num) 2
              ((nproduct:(num->bool)->(num->num)->num)
               ((m:num)..(n:num))
              (\(i:num). (i:num))) [28]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG])),5,4,3,11,16,15,14,18,27;
          (i:num) + 1 <=
          (index:num->num->num) 2
          ((nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
          (\(i:num). (i:num))) [29] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "\\i:num. i"; parse_term "m..n"; parse_term "k:num"]
     NPRODUCT_DELETE)),5,4,3,11,16,15,14,18,28;
          (?(x:num).
               ((m:num) <= (x:num) /\ (x:num) <= (n:num)) /\
               (x:num) = 0) \/
          (i:num) + 1 <=
          (index:num->num->num) 2
          ((nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
          (\(i:num). (i:num))) [30]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),5,4,3,11,16,15,14,18,29;
          (nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
          (\(i:num). (i:num)) =
          0 \/
          2 = 1 \/
          (i:num) + 1 <=
          (index:num->num->num) 2
          ((nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
          (\(i:num). (i:num))) [31] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [ARITH;
  DE_MORGAN_THM;
  NPRODUCT_EQ_0;
  FINITE_NUMSEG;
  FINITE_DELETE;
  IN_NUMSEG;
  IN_DELETE]),5,4,3,11,16,15,14,18,30;
          (num_divides:num->num->bool) (2 EXP ((i:num) + 1))
          ((nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
          (\(i:num). (i:num))) [32]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRIMEPOW_DIVIDES_INDEX]),5,4,3,11,16,15,14,18,31;
          !(l:num).
              ((m:num) <= (l:num) /\ (l:num) <= (n:num)) /\
              ~((l:num) = (k:num))
              ==> (num_divides:num->num->bool) (2 EXP ((i:num) + 1))
                  ((nproduct:(num->bool)->(num->num)->num)
                   (((m:num)..(n:num)) DELETE (l:num))
                  (\(j:num). (j:num))) [33]
          proof
            let l be num;
            ~((l:num) = (k:num))
            ==> (l:num) <= (n:num)
            ==> (m:num) <= (l:num)
            ==> (num_divides:num->num->bool) (2 EXP ((i:num) + 1))
                ((nproduct:(num->bool)->(num->num)->num)
                 (((m:num)..(n:num)) DELETE (l:num))
                (\(j:num). (j:num))) [34]
            proof
              assume ~((l:num) = (k:num)) [35];
              assume (l:num) <= (n:num) [36];
              assume (m:num) <= (l:num) [37];
              ~((l:num) = 0) /\
              ~(?(x:num).
                    (((m:num) <= (x:num) /\ (x:num) <= (n:num)) /\
                     ~((x:num) = (l:num))) /\
                    (x:num) = 0) [38]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,4,3,11,16,15,14,18,37,36,35;
              (index:num->num->num) 2 (l:num) +
              (index:num->num->num) 2
              ((nproduct:(num->bool)->(num->num)->num)
               (((m:num)..(n:num)) DELETE (l:num))
              (\(i:num). (i:num))) =
              (index:num->num->num) 2
              ((nproduct:(num->bool)->(num->num)->num)
               ((m:num)..(n:num))
              (\(i:num). (i:num)))
              ==> (~((k:num) = 0) /\
                   ~(?(x:num).
                         (((m:num) <= (x:num) /\ (x:num) <= (n:num)) /\
                          ~((x:num) = (k:num))) /\
                         (x:num) = 0)
                   ==> (index:num->num->num) 2 (k:num) + (i:num) =
                       (index:num->num->num) 2
                       ((nproduct:(num->bool)->(num->num)->num)
                        ((m:num)..(n:num))
                       (\(i:num). (i:num))))
              ==> (i:num) + 1 <=
                  (index:num->num->num) 2
                  ((nproduct:(num->bool)->(num->num)->num)
                   (((m:num)..(n:num)) DELETE (l:num))
                  (\(j:num). (j:num))) [39]
              proof
                assume (index:num->num->num) 2 (l:num) +
                       (index:num->num->num) 2
                       ((nproduct:(num->bool)->(num->num)->num)
                        (((m:num)..(n:num)) DELETE (l:num))
                       (\(i:num). (i:num))) =
                       (index:num->num->num) 2
                       ((nproduct:(num->bool)->(num->num)->num)
                        ((m:num)..(n:num))
                       (\(i:num). (i:num))) [40];
                (((m:num) <= (l:num) /\ (l:num) <= (n:num)) /\
                 ~((l:num) = (k:num))
                 ==> (index:num->num->num) 2 (l:num) <
                     (index:num->num->num) 2 (k:num))
                ==> (index:num->num->num) 2 (k:num) + (i:num) =
                    (index:num->num->num) 2 (l:num) +
                    (index:num->num->num) 2
                    ((nproduct:(num->bool)->(num->num)->num)
                     (((m:num)..(n:num)) DELETE (l:num))
                    (\(i:num). (i:num)))
                ==> (i:num) + 1 <=
                    (index:num->num->num) 2
                    ((nproduct:(num->bool)->(num->num)->num)
                     (((m:num)..(n:num)) DELETE (l:num))
                    (\(j:num). (j:num))) [41]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,4,3,11,16,15,18,37,36,35;
                (index:num->num->num) 2 (k:num) + (i:num) =
                (index:num->num->num) 2 (l:num) +
                (index:num->num->num) 2
                ((nproduct:(num->bool)->(num->num)->num)
                 (((m:num)..(n:num)) DELETE (l:num))
                (\(i:num). (i:num)))
                ==> (i:num) + 1 <=
                    (index:num->num->num) 2
                    ((nproduct:(num->bool)->(num->num)->num)
                     (((m:num)..(n:num)) DELETE (l:num))
                    (\(j:num). (j:num))) [42]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "l:num")))),5,4,3,11,16,15,14,18,37,36,35,41;
                (index:num->num->num) 2 (k:num) + (i:num) =
                (index:num->num->num) 2
                ((nproduct:(num->bool)->(num->num)->num)
                 ((m:num)..(n:num))
                (\(i:num). (i:num)))
                ==> (i:num) + 1 <=
                    (index:num->num->num) 2
                    ((nproduct:(num->bool)->(num->num)->num)
                     (((m:num)..(n:num)) DELETE (l:num))
                    (\(j:num). (j:num))) [43]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) SUBST1_TAC SYM)),5,4,3,11,16,15,14,18,37,36,35,40,42;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,3,11,16,15,14,18,37,36,35,40,19,43;
              (~((l:num) = 0) /\
               ~(?(x:num).
                     (((m:num) <= (x:num) /\ (x:num) <= (n:num)) /\
                      ~((x:num) = (l:num))) /\
                     (x:num) = 0)
               ==> (index:num->num->num) 2 (l:num) +
                   (index:num->num->num) 2
                   ((nproduct:(num->bool)->(num->num)->num)
                    (((m:num)..(n:num)) DELETE (l:num))
                   (\(i:num). (i:num))) =
                   (index:num->num->num) 2
                   ((nproduct:(num->bool)->(num->num)->num)
                    ((m:num)..(n:num))
                   (\(i:num). (i:num))))
              ==> (~((k:num) = 0) /\
                   ~(?(x:num).
                         (((m:num) <= (x:num) /\ (x:num) <= (n:num)) /\
                          ~((x:num) = (k:num))) /\
                         (x:num) = 0)
                   ==> (index:num->num->num) 2 (k:num) + (i:num) =
                       (index:num->num->num) 2
                       ((nproduct:(num->bool)->(num->num)->num)
                        ((m:num)..(n:num))
                       (\(i:num). (i:num))))
              ==> (i:num) + 1 <=
                  (index:num->num->num) 2
                  ((nproduct:(num->bool)->(num->num)->num)
                   (((m:num)..(n:num)) DELETE (l:num))
                  (\(j:num). (j:num))) [44]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),5,4,3,11,16,15,14,18,37,36,35,38,39;
              (~((l:num) = 0) /\
               ~(?(x:num).
                     (x:num) IN ((m:num)..(n:num)) DELETE (l:num) /\
                     (x:num) = 0)
               ==> (index:num->num->num) 2 (l:num) +
                   (index:num->num->num) 2
                   ((nproduct:(num->bool)->(num->num)->num)
                    (((m:num)..(n:num)) DELETE (l:num))
                   (\(i:num). (i:num))) =
                   (index:num->num->num) 2
                   ((nproduct:(num->bool)->(num->num)->num)
                    ((m:num)..(n:num))
                   (\(i:num). (i:num))))
              ==> (~((k:num) = 0) /\
                   ~(?(x:num).
                         (x:num) IN ((m:num)..(n:num)) DELETE (k:num) /\
                         (x:num) = 0)
                   ==> (index:num->num->num) 2 (k:num) + (i:num) =
                       (index:num->num->num) 2
                       ((nproduct:(num->bool)->(num->num)->num)
                        ((m:num)..(n:num))
                       (\(i:num). (i:num))))
              ==> (i:num) + 1 <=
                  (index:num->num->num) 2
                  ((nproduct:(num->bool)->(num->num)->num)
                   (((m:num)..(n:num)) DELETE (l:num))
                  (\(j:num). (j:num))) [45]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DELETE; IN_NUMSEG]),5,4,3,11,16,15,14,18,37,36,35,44;
              ((prime:num->bool) 2 /\
               ~((l:num) = 0) /\
               ~((nproduct:(num->bool)->(num->num)->num)
                 (((m:num)..(n:num)) DELETE (l:num))
                 (\(i:num). (i:num)) =
                 0)
               ==> (index:num->num->num) 2 (l:num) +
                   (index:num->num->num) 2
                   ((nproduct:(num->bool)->(num->num)->num)
                    (((m:num)..(n:num)) DELETE (l:num))
                   (\(i:num). (i:num))) =
                   (index:num->num->num) 2
                   ((nproduct:(num->bool)->(num->num)->num)
                    ((m:num)..(n:num))
                   (\(i:num). (i:num))))
              ==> ((prime:num->bool) 2 /\
                   ~((k:num) = 0) /\
                   ~((nproduct:(num->bool)->(num->num)->num)
                     (((m:num)..(n:num)) DELETE (k:num))
                     (\(i:num). (i:num)) =
                     0)
                   ==> (index:num->num->num) 2 (k:num) + (i:num) =
                       (index:num->num->num) 2
                       ((nproduct:(num->bool)->(num->num)->num)
                        ((m:num)..(n:num))
                       (\(i:num). (i:num))))
              ==> (i:num) + 1 <=
                  (index:num->num->num) 2
                  ((nproduct:(num->bool)->(num->num)->num)
                   (((m:num)..(n:num)) DELETE (l:num))
                  (\(j:num). (j:num))) [46]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC [NPRODUCT_EQ_0; FINITE_NUMSEG; FINITE_DELETE; PRIME_2]),5,4,3,11,16,15,14,18,37,36,35,45;
              (index:num->num->num) 2
              ((l:num) *
               (nproduct:(num->bool)->(num->num)->num)
               (((m:num)..(n:num)) DELETE (l:num))
               (\(i:num). (i:num))) =
              (index:num->num->num) 2
              ((nproduct:(num->bool)->(num->num)->num)
               ((m:num)..(n:num))
              (\(i:num). (i:num)))
              ==> (index:num->num->num) 2
                  ((k:num) *
                   (nproduct:(num->bool)->(num->num)->num)
                   (((m:num)..(n:num)) DELETE (k:num))
                   (\(i:num). (i:num))) =
                  (index:num->num->num) 2
                  ((nproduct:(num->bool)->(num->num)->num)
                   ((m:num)..(n:num))
                  (\(i:num). (i:num)))
              ==> (i:num) + 1 <=
                  (index:num->num->num) 2
                  ((nproduct:(num->bool)->(num->num)->num)
                   (((m:num)..(n:num)) DELETE (l:num))
                  (\(j:num). (j:num))) [47]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (IMP_REWRITE_TAC [INDEX_MUL]),5,4,3,11,16,15,14,18,37,36,35,46;
              (k:num) *
              (nproduct:(num->bool)->(num->num)->num)
              (((m:num)..(n:num)) DELETE (k:num))
              (\(i:num). (i:num)) =
              (nproduct:(num->bool)->(num->num)->num)
              ((m:num)..(n:num))
              (\(i:num). (i:num)) /\
              (l:num) *
              (nproduct:(num->bool)->(num->num)->num)
              (((m:num)..(n:num)) DELETE (l:num))
              (\(i:num). (i:num)) =
              (nproduct:(num->bool)->(num->num)->num)
              ((m:num)..(n:num))
              (\(i:num). (i:num))
              ==> (i:num) + 1 <=
                  (index:num->num->num) 2
                  ((nproduct:(num->bool)->(num->num)->num)
                   (((m:num)..(n:num)) DELETE (l:num))
                  (\(j:num). (j:num))) [48]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN ((o) MP_TAC (AP_TERM (parse_term "index 2"))))),5,4,3,11,16,15,14,18,37,36,35,47;
              ((FINITE:(num->bool)->bool) ((m:num)..(n:num)) /\
               (k:num) IN (m:num)..(n:num)
               ==> (\(i:num). (i:num)) (k:num) *
                   (nproduct:(num->bool)->(num->num)->num)
                   (((m:num)..(n:num)) DELETE (k:num))
                   (\(i:num). (i:num)) =
                   (nproduct:(num->bool)->(num->num)->num)
                   ((m:num)..(n:num))
                   (\(i:num). (i:num)))
              ==> ((FINITE:(num->bool)->bool) ((m:num)..(n:num)) /\
                   (l:num) IN (m:num)..(n:num)
                   ==> (\(i:num). (i:num)) (l:num) *
                       (nproduct:(num->bool)->(num->num)->num)
                       (((m:num)..(n:num)) DELETE (l:num))
                       (\(i:num). (i:num)) =
                       (nproduct:(num->bool)->(num->num)->num)
                       ((m:num)..(n:num))
                       (\(i:num). (i:num)))
              ==> (i:num) + 1 <=
                  (index:num->num->num) 2
                  ((nproduct:(num->bool)->(num->num)->num)
                   (((m:num)..(n:num)) DELETE (l:num))
                  (\(j:num). (j:num))) [49]
                by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG; IMP_IMP])),5,4,3,11,16,15,14,18,37,36,35,48;
              ((FINITE:(num->bool)->bool) ((m:num)..(n:num)) /\
               (l:num) IN (m:num)..(n:num)
               ==> (\(i:num). (i:num)) (l:num) *
                   (nproduct:(num->bool)->(num->num)->num)
                   (((m:num)..(n:num)) DELETE (l:num))
                   (\(i:num). (i:num)) =
                   (nproduct:(num->bool)->(num->num)->num)
                   ((m:num)..(n:num))
                   (\(i:num). (i:num)))
              ==> (i:num) + 1 <=
                  (index:num->num->num) 2
                  ((nproduct:(num->bool)->(num->num)->num)
                   (((m:num)..(n:num)) DELETE (l:num))
                  (\(j:num). (j:num))) [50] by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "\\i:num. i"; parse_term "m..n"; parse_term "k:num"]
     NPRODUCT_DELETE))),5,4,3,11,16,15,14,18,37,36,35,49;
              (i:num) + 1 <=
              (index:num->num->num) 2
              ((nproduct:(num->bool)->(num->num)->num)
               (((m:num)..(n:num)) DELETE (l:num))
              (\(j:num). (j:num))) [51] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL [parse_term "\\i:num. i"; parse_term "m..n"; parse_term "l:num"]
     NPRODUCT_DELETE)),5,4,3,11,16,15,14,18,37,36,35,50;
              (?(x:num).
                   (((m:num) <= (x:num) /\ (x:num) <= (n:num)) /\
                    ~((x:num) = (l:num))) /\
                   (x:num) = 0) \/
              (i:num) + 1 <=
              (index:num->num->num) 2
              ((nproduct:(num->bool)->(num->num)->num)
               (((m:num)..(n:num)) DELETE (l:num))
              (\(j:num). (j:num))) [52]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),5,4,3,11,16,15,14,18,37,36,35,51;
              (nproduct:(num->bool)->(num->num)->num)
              (((m:num)..(n:num)) DELETE (l:num))
              (\(j:num). (j:num)) =
              0 \/
              2 = 1 \/
              (i:num) + 1 <=
              (index:num->num->num) 2
              ((nproduct:(num->bool)->(num->num)->num)
               (((m:num)..(n:num)) DELETE (l:num))
              (\(j:num). (j:num))) [53] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [ARITH;
  DE_MORGAN_THM;
  NPRODUCT_EQ_0;
  FINITE_NUMSEG;
  FINITE_DELETE;
  IN_NUMSEG;
  IN_DELETE]),5,4,3,11,16,15,14,18,37,36,35,52;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRIMEPOW_DIVIDES_INDEX]),5,4,3,11,16,15,14,18,37,36,35,53;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),5,4,3,11,16,15,14,18,34;
          !(i':num).
              ((m:num) <= (i':num) /\ (i':num) <= (n:num)) /\
              ~((i':num) = (k:num))
              ==> (num_divides:num->num->bool) (2 EXP ((i:num) + 1))
                  ((nproduct:(num->bool)->(num->num)->num)
                   (((m:num)..(n:num)) DELETE (i':num))
                  (\(j:num). (j:num))) [54]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "l:num")),5,4,3,11,16,15,14,18,33;
          (FINITE:(num->bool)->bool)
          (((m:num)..(n:num)) DELETE (k:num)) /\
          (!(i':num).
               (i':num) IN ((m:num)..(n:num)) DELETE (k:num)
               ==> (num_divides:num->num->bool) (2 EXP ((i:num) + 1))
                   ((\(i:num).
                         (nproduct:(num->bool)->(num->num)->num)
                         (((m:num)..(n:num)) DELETE (i:num))
                         (\(j:num). (j:num)))
                   (i':num))) [55]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG; FINITE_DELETE; IN_NUMSEG; IN_DELETE])),5,4,3,11,16,15,14,18,54;
          (num_divides:num->num->bool) (2 EXP ((i:num) + 1))
          ((nsum:(num->bool)->(num->num)->num)
           (((m:num)..(n:num)) DELETE (k:num))
          (\(i:num).
               (nproduct:(num->bool)->(num->num)->num)
               (((m:num)..(n:num)) DELETE (i:num))
               (\(j:num). (j:num)))) [56]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIVIDES_NSUM),5,4,3,11,16,15,14,18,55;
          ~(?(x:num).
                (((m:num) <= (x:num) /\ (x:num) <= (n:num)) /\
                 ~((x:num) = (k:num))) /\
                (x:num) = 0) /\
          ~((i:num) + 1 <= (i:num)) [57]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),5,4,3,11,16,15,14,18;
          ~(?(x:num).
                (((m:num) <= (x:num) /\ (x:num) <= (n:num)) /\
                 ~((x:num) = (k:num))) /\
                (x:num) = 0) /\
          ~((i:num) + 1 <=
            (index:num->num->num) 2
            ((nproduct:(num->bool)->(num->num)->num)
             (((m:num)..(n:num)) DELETE (k:num))
            (\(j:num). (j:num)))) [58]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,11,16,15,14,18,57;
          ~((nproduct:(num->bool)->(num->num)->num)
            (((m:num)..(n:num)) DELETE (k:num))
            (\(j:num). (j:num)) =
            0 \/
            2 = 1 \/
            (i:num) + 1 <=
            (index:num->num->num) 2
            ((nproduct:(num->bool)->(num->num)->num)
             (((m:num)..(n:num)) DELETE (k:num))
            (\(j:num). (j:num)))) [59] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC
  [ARITH;
  DE_MORGAN_THM;
  NPRODUCT_EQ_0;
  FINITE_NUMSEG;
  FINITE_DELETE;
  IN_NUMSEG;
  IN_DELETE]),5,4,3,11,16,15,14,18,58;
          ~(num_divides:num->num->bool) (2 EXP ((i:num) + 1))
           ((nproduct:(num->bool)->(num->num)->num)
            (((m:num)..(n:num)) DELETE (k:num))
           (\(j:num). (j:num))) [60]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PRIMEPOW_DIVIDES_INDEX]),5,4,3,11,16,15,14,18,59;
          (num_divides:num->num->bool) (2 EXP ((i:num) + 1))
          ((nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
          (\(i:num). (i:num))) /\
          (num_divides:num->num->bool) (2 EXP ((i:num) + 1))
          ((nsum:(num->bool)->(num->num)->num)
           (((m:num)..(n:num)) DELETE (k:num))
          (\(i:num).
               (nproduct:(num->bool)->(num->num)->num)
               (((m:num)..(n:num)) DELETE (i:num))
               (\(j:num). (j:num)))) /\
          ~(num_divides:num->num->bool) (2 EXP ((i:num) + 1))
           ((nproduct:(num->bool)->(num->num)->num)
            (((m:num)..(n:num)) DELETE (k:num))
           (\(j:num). (j:num))) [61]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),5,4,3,11,16,15,14,18,32,56,60;
          ?(p:num).
              (num_divides:num->num->bool) (p:num)
              ((nproduct:(num->bool)->(num->num)->num)
               ((m:num)..(n:num))
              (\(i:num). (i:num))) /\
              (num_divides:num->num->bool) (p:num)
              ((nsum:(num->bool)->(num->num)->num)
               (((m:num)..(n:num)) DELETE (k:num))
              (\(i:num).
                   (nproduct:(num->bool)->(num->num)->num)
                   (((m:num)..(n:num)) DELETE (i:num))
                   (\(j:num). (j:num)))) /\
              ~(num_divides:num->num->bool) (p:num)
               ((nproduct:(num->bool)->(num->num)->num)
                (((m:num)..(n:num)) DELETE (k:num))
               (\(j:num). (j:num))) [62]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "2 EXP (i + 1)")),5,4,3,11,16,15,14,18,61;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (EQT_ELIM
     (thenc_ (REWRITE_CONV [IMP_CONJ; CONTRAPOS_THM])
        ((o) EQT_INTRO NUMBER_RULE)
        (parse_term
           "!p. p divides r /\\ p divides n /\\ ~(p divides m)\n       ==> ~(r divides (m + n))")))),5,4,3,11,16,15,14,18,62;
        ~(num_divides:num->num->bool)
         ((nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
         (\(i:num). (i:num)))
         ((nproduct:(num->bool)->(num->num)->num)
          (((m:num)..(n:num)) DELETE (k:num))
          (\(j:num). (j:num)) +
          (nsum:(num->bool)->(num->num)->num)
          (((m:num)..(n:num)) DELETE (k:num))
          (\(i:num).
               (nproduct:(num->bool)->(num->num)->num)
               (((m:num)..(n:num)) DELETE (i:num))
               (\(j:num). (j:num)))) [63]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "i = index 2 (nproduct ((m..n) DELETE k) (\\j. j))")),5,4,3,11,16,15,14,17;
        (nproduct:(num->bool)->(num->num)->num)
        (((m:num)..(n:num)) DELETE (k:num))
        (\(j:num). (j:num)) +
        (nsum:(num->bool)->(num->num)->num)
        (((m:num)..(n:num)) DELETE (k:num))
        (\(i:num).
             (nproduct:(num->bool)->(num->num)->num)
             (((m:num)..(n:num)) DELETE (i:num))
             (\(j:num). (j:num))) =
        (nsum:(num->bool)->(num->num)->num) ((m:num)..(n:num))
        (\(i:num).
             (nproduct:(num->bool)->(num->num)->num)
             (((m:num)..(n:num)) DELETE (i:num))
             (\(j:num). (j:num)))
        ==> ~(num_divides:num->num->bool)
             ((nproduct:(num->bool)->(num->num)->num)
              ((m:num)..(n:num))
             (\(i:num). (i:num)))
             ((nsum:(num->bool)->(num->num)->num) ((m:num)..(n:num))
             (\(k:num).
                  (nproduct:(num->bool)->(num->num)->num)
                  (((m:num)..(n:num)) DELETE (k:num))
                  (\(i:num). (i:num)))) [64]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST1_TAC SYM)),5,4,3,11,16,15,14,63;
        ((FINITE:(num->bool)->bool) ((m:num)..(n:num)) /\
         (k:num) IN (m:num)..(n:num)
         ==> (\(i:num).
                  (nproduct:(num->bool)->(num->num)->num)
                  (((m:num)..(n:num)) DELETE (i:num))
                  (\(j:num). (j:num)))
             (k:num) +
             (nsum:(num->bool)->(num->num)->num)
             (((m:num)..(n:num)) DELETE (k:num))
             (\(i:num).
                  (nproduct:(num->bool)->(num->num)->num)
                  (((m:num)..(n:num)) DELETE (i:num))
                  (\(j:num). (j:num))) =
             (nsum:(num->bool)->(num->num)->num) ((m:num)..(n:num))
             (\(i:num).
                  (nproduct:(num->bool)->(num->num)->num)
                  (((m:num)..(n:num)) DELETE (i:num))
                  (\(j:num). (j:num))))
        ==> ~(num_divides:num->num->bool)
             ((nproduct:(num->bool)->(num->num)->num)
              ((m:num)..(n:num))
             (\(i:num). (i:num)))
             ((nsum:(num->bool)->(num->num)->num) ((m:num)..(n:num))
             (\(k:num).
                  (nproduct:(num->bool)->(num->num)->num)
                  (((m:num)..(n:num)) DELETE (k:num))
                  (\(i:num). (i:num)))) [65]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_NUMSEG; FINITE_NUMSEG])),5,4,3,11,16,15,14,64;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\i. nproduct((m..n) DELETE i) (\\j. j)";
     parse_term "m..n";
     parse_term "k:num"] NSUM_DELETE)),5,4,3,11,16,15,14,65;
      (?(k:num).
           ((m:num) <= (k:num) /\ (k:num) <= (n:num)) /\
           (!(l:num).
                ((m:num) <= (l:num) /\ (l:num) <= (n:num)) /\
                ~((l:num) = (k:num))
                ==> (index:num->num->num) 2 (l:num) <
                    (index:num->num->num) 2 (k:num)))
      ==> ~(num_divides:num->num->bool)
           ((nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
           (\(i:num). (i:num)))
           ((nsum:(num->bool)->(num->num)->num) ((m:num)..(n:num))
           (\(k:num).
                (nproduct:(num->bool)->(num->num)->num)
                (((m:num)..(n:num)) DELETE (k:num))
                (\(i:num). (i:num)))) [66]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k:num") STRIP_ASSUME_TAC)),5,4,3,11,13;
      (1 <= (m:num) /\ (m:num) <= (n:num)
       ==> (?(k:num).
                (k:num) IN (m:num)..(n:num) /\
                (!(l:num).
                     (l:num) IN (m:num)..(n:num) /\
                     ~((l:num) = (k:num))
                     ==> (index:num->num->num) 2 (l:num) <
                         (index:num->num->num) 2 (k:num))))
      ==> ~(num_divides:num->num->bool)
           ((nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
           (\(i:num). (i:num)))
           ((nsum:(num->bool)->(num->num)->num) ((m:num)..(n:num))
           (\(k:num).
                (nproduct:(num->bool)->(num->num)->num)
                (((m:num)..(n:num)) DELETE (k:num))
                (\(i:num). (i:num)))) [67]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_NUMSEG]),5,4,3,11,66;
      ~(num_divides:num->num->bool)
       ((nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
       (\(i:num). (i:num)))
       ((nsum:(num->bool)->(num->num)->num) ((m:num)..(n:num))
       (\(k:num).
            (nproduct:(num->bool)->(num->num)->num)
            (((m:num)..(n:num)) DELETE (k:num))
            (\(i:num). (i:num)))) [68]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC
  (SPECL [parse_term "m:num"; parse_term "n:num"] NUMSEG_MAXIMAL_INDEX_2)),5,4,3,11,67;
      ~(?(x:num).
            ((m:num) <= (x:num) /\ (x:num) <= (n:num)) /\ (x:num) = 0) /\
      ~(num_divides:num->num->bool)
       ((nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
       (\(i:num). (i:num)))
       ((nsum:(num->bool)->(num->num)->num) ((m:num)..(n:num))
       (\(k:num).
            (nproduct:(num->bool)->(num->num)->num)
            (((m:num)..(n:num)) DELETE (k:num))
            (\(i:num). (i:num)))) [69]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),5,4,3,11,12,68;
      ~((nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
        (\(i:num). (i:num)) =
        0 \/
        (num_divides:num->num->bool)
        ((nproduct:(num->bool)->(num->num)->num) ((m:num)..(n:num))
        (\(i:num). (i:num)))
        ((nsum:(num->bool)->(num->num)->num) ((m:num)..(n:num))
        (\(k:num).
             (nproduct:(num->bool)->(num->num)->num)
             (((m:num)..(n:num)) DELETE (k:num))
             (\(i:num). (i:num))))) [70]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC [NPRODUCT_EQ_0; FINITE_NUMSEG; IN_NUMSEG; DE_MORGAN_THM]),5,4,3,11,69;
      ~(integer:real->bool)
       ((real_div:real->real->real)
        ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
        (\(k:num).
             (product:(num->bool)->(num->real)->real)
             (((m:num)..(n:num)) DELETE (k:num))
             (\(i:num). (real_of_num:num->real)(i:num))))
       ((product:(num->bool)->(num->real)->real) ((m:num)..(n:num))
       (\(i:num). (real_of_num:num->real)(i:num)))) [71] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SIMP_TAC
  [GSYM REAL_OF_NUM_NPRODUCT;
  FINITE_NUMSEG;
  GSYM REAL_OF_NUM_SUM;
  FINITE_DELETE;
  INTEGER_DIV]),5,4,3,11,70;
      ~(integer:real->bool)
       ((sum:(num->bool)->(num->real)->real) ((m:num)..(n:num))
       (\(k:num).
            (real_inv:real->real) ((real_of_num:num->real)(k:num)))) [72]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"!m n. 1 <= m\\n           ==> sum(m..n) (\\\\k. inv(&k)) =\\n               (sum(m..n) (\\\\k. product ((m..n) DELETE k) (\\\\i. &i))) /\\n               product(m..n) (\\\\i. &i)\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (then_\n                           (then_\n                              (then_\n                                 (then_ (REPEAT STRIP_TAC)\n                                    (REWRITE_TAC [real_div; GSYM SUM_RMUL]))\n                                 (MATCH_MP_TAC SUM_EQ_NUMSEG))\n                              (X_GEN_TAC (parse_term \"k:num\"))) STRIP_TAC)\n                        (REWRITE_TAC []))\n                     (MATCH_MP_TAC\n                        (REAL_FIELD\n                           (parse_term\n                              \"~(x = &0) /\\\\ ~(z = &0) /\\\\ x * y = z\\n      ==> inv x = y * inv z\"))))\n                  (ASM_SIMP_TAC\n                     [PRODUCT_EQ_0; FINITE_NUMSEG; IN_NUMSEG; REAL_OF_NUM_EQ]))\n               (REPEAT (thenl_ CONJ_TAC [ASM_ARITH_TAC; ALL_TAC])))\n            (MP_TAC\n               (ISPECL\n                  [parse_term \"\\\\i. &i\";\n                  parse_term \"m..n\";\n                  parse_term \"k:num\"] PRODUCT_DELETE)))\n         (ASM_REWRITE_TAC [FINITE_NUMSEG; IN_NUMSEG]))) in\nASM_SIMP_TAC [lemma]"),5,4,3,11,71;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),5,4,3,11,72;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n:num = m")),5,4,3,6,10;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

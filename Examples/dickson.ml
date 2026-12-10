(* ========================================================================= *)
(* Dickson's lemma. This is a direct application of the minimal bad sequence *)
(* argument a la Nash-Williams (MINIMAL_BAD_SEQUENCE). There is also a proof *)
(* of the same result in "Library/wo.ml" as part of a more systematic theory *)
(* of well quasi-orderings.                                                  *)
(* ========================================================================= *)

let DICKSON = Miz3_inline.prove
 (`!n x:num->num->num. ?i j. i < j /\ (!k. k < n ==> x i k <= x j k)`,
  ("@binding:Examples/dickson.ml:8:4:DICKSON:0", {miz|!(n:num) (x:num->num->num).
    ?(i:num) (j:num).
        (i:num) < (j:num) /\
        (!(k:num).
             (k:num) < (n:num)
             ==> (x:num->num->num) (i:num) (k:num) <=
                 (x:num->num->num) (j:num) (k:num)) [1]
proof
  !(bad:num->(num->num->num)->bool).
      (\(n:num) (x:num->num->num).
           !(i:num) (j:num).
               (i:num) < (j:num)
               ==> (?(k:num).
                        (k:num) < (n:num) /\
                        (x:num->num->num) (j:num) (k:num) <
                        (x:num->num->num) (i:num) (k:num))) =
      (bad:num->(num->num->num)->bool)
      ==> (!(n:num) (x:num->num->num).
               ?(i:num) (j:num).
                   (i:num) < (j:num) /\
                   (!(k:num).
                        (k:num) < (n:num)
                        ==> (x:num->num->num) (i:num) (k:num) <=
                            (x:num->num->num) (j:num) (k:num))) [2]
  proof
    let bad be num->(num->num->num)->bool;
    assume (\(n:num) (x:num->num->num).
                !(i:num) (j:num).
                    (i:num) < (j:num)
                    ==> (?(k:num).
                             (k:num) < (n:num) /\
                             (x:num->num->num) (j:num) (k:num) <
                             (x:num->num->num) (i:num) (k:num))) =
           (bad:num->(num->num->num)->bool) [3];
    !(x:num->num->num).
        ~(!(i:num) (j:num).
              (i:num) < (j:num)
              ==> (?(k:num).
                       (k:num) < 0 /\
                       (x:num->num->num) (j:num) (k:num) <
                       (x:num->num->num) (i:num) (k:num))) [4]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [LT]),3;
    !(x:num->num->num).
        ~(bad:num->(num->num->num)->bool) 0 (x:num->num->num) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (EXPAND_TAC "bad"),3,4;
    !(n:num).
        (!(x:num->num->num).
             ~(bad:num->(num->num->num)->bool) (n:num)
              (x:num->num->num))
        ==> (!(x:num->num->num).
                 ~(bad:num->(num->num->num)->bool)
                  ((SUC:num->num) (n:num))
                  (x:num->num->num)) [6]
    proof
      let n be num;
      assume !(x:num->num->num).
                 ~(bad:num->(num->num->num)->bool) (n:num)
                  (x:num->num->num) [7];
      (?(x:num->num->num).
           (bad:num->(num->num->num)->bool) ((SUC:num->num) (n:num))
           (x:num->num->num))
      ==> (F:bool) [8]
      proof
        assume ?(x:num->num->num).
                   (bad:num->(num->num->num)->bool)
                   ((SUC:num->num) (n:num))
                   (x:num->num->num) [9];
        (WF:((num->num)->(num->num)->bool)->bool)
        (\(_115014:num->num) (_115015:num->num).
             (_115014:num->num) (n:num) < (_115015:num->num) (n:num)) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (MATCH_ACCEPT_TAC (MATCH_MP WF_MEASURE_GEN WF_num)),3,7,9;
        !(x:num->num->num).
            ~(bad:num->(num->num->num)->bool) ((SUC:num->num) (n:num))
             (x:num->num->num)
            ==> (?(j:num).
                     !(x':num->num->num).
                         (!(i:num).
                              (i:num) < (j:num)
                              ==> (x':num->num->num) (i:num) =
                                  (x:num->num->num) (i:num))
                         ==> ~(bad:num->(num->num->num)->bool)
                              ((SUC:num->num) (n:num))
                              (x':num->num->num)) [11]
        proof
          let x be num->num->num;
          !(j:num) (i:num).
              (i:num) < (j:num) /\
              ~(?(k:num).
                    (k:num) < (SUC:num->num) (n:num) /\
                    (x:num->num->num) (j:num) (k:num) <
                    (x:num->num->num) (i:num) (k:num))
              ==> (?(j':num).
                       !(x':num->num->num).
                           (!(i':num).
                                (i':num) < (j':num)
                                ==> (x':num->num->num) (i':num) =
                                    (x:num->num->num) (i':num))
                           ==> (?(i':num) (j'':num).
                                    (i':num) < (j'':num) /\
                                    ~(?(k:num).
                                          (k:num) <
                                          (SUC:num->num) (n:num) /\
                                          (x':num->num->num) (j'':num)
                                          (k:num) <
                                          (x':num->num->num) (i':num)
                                          (k:num)))) [12]
          proof
            let j i be num;
            ~(?(k:num).
                  (k:num) < (SUC:num->num) (n:num) /\
                  (x:num->num->num) (j:num) (k:num) <
                  (x:num->num->num) (i:num) (k:num))
            ==> (i:num) < (j:num)
            ==> (?(j':num).
                     !(x':num->num->num).
                         (!(i':num).
                              (i':num) < (j':num)
                              ==> (x':num->num->num) (i':num) =
                                  (x:num->num->num) (i':num))
                         ==> (?(i':num) (j'':num).
                                  (i':num) < (j'':num) /\
                                  ~(?(k:num).
                                        (k:num) <
                                        (SUC:num->num) (n:num) /\
                                        (x':num->num->num) (j'':num)
                                        (k:num) <
                                        (x':num->num->num) (i':num)
                                        (k:num)))) [13]
            proof
              assume ~(?(k:num).
                           (k:num) < (SUC:num->num) (n:num) /\
                           (x:num->num->num) (j:num) (k:num) <
                           (x:num->num->num) (i:num) (k:num)) [14];
              assume (i:num) < (j:num) [15];
              !(y:num->num->num).
                  (!(i:num).
                       (i:num) < (SUC:num->num) (j:num)
                       ==> (y:num->num->num) (i:num) =
                           (x:num->num->num) (i:num))
                  ==> (?(i:num) (j':num).
                           (i:num) < (j':num) /\
                           ~(?(k:num).
                                 (k:num) < (SUC:num->num) (n:num) /\
                                 (y:num->num->num) (j':num) (k:num) <
                                 (y:num->num->num) (i:num) (k:num))) [16]
              proof
                let y be num->num->num;
                (!(i:num).
                     (i:num) < (j:num) \/ (i:num) = (j:num)
                     ==> (y:num->num->num) (i:num) =
                         (x:num->num->num) (i:num))
                ==> (?(i:num) (j':num).
                         (i:num) < (j':num) /\
                         ~(?(k:num).
                               (k:num) < (SUC:num->num) (n:num) /\
                               (y:num->num->num) (j':num) (k:num) <
                               (y:num->num->num) (i:num) (k:num))) [17]
                proof
                  assume !(i:num).
                             (i:num) < (j:num) \/ (i:num) = (j:num)
                             ==> (y:num->num->num) (i:num) =
                                 (x:num->num->num) (i:num) [18];
                  (i:num) < (j:num) /\
                  ~(?(k:num).
                        (k:num) < (SUC:num->num) (n:num) /\
                        (y:num->num->num) (j:num) (k:num) <
                        (y:num->num->num) (i:num) (k:num)) [19]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,7,9,15,14,18;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC [parse_term "i:num"; parse_term "j:num"]),3,7,9,15,14,18,19;
                (!(i:num).
                     (i:num) <= (j:num)
                     ==> (y:num->num->num) (i:num) =
                         (x:num->num->num) (i:num))
                ==> (?(i:num) (j':num).
                         (i:num) < (j':num) /\
                         ~(?(k:num).
                               (k:num) < (SUC:num->num) (n:num) /\
                               (y:num->num->num) (j':num) (k:num) <
                               (y:num->num->num) (i:num) (k:num))) [20]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_LT]),3,7,9,15,14,17;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [LT_SUC_LE]),3,7,9,15,14,20;
              !(x':num->num->num).
                  (!(i:num).
                       (i:num) < (SUC:num->num) (j:num)
                       ==> (x':num->num->num) (i:num) =
                           (x:num->num->num) (i:num))
                  ==> (?(i:num) (j':num).
                           (i:num) < (j':num) /\
                           ~(?(k:num).
                                 (k:num) < (SUC:num->num) (n:num) /\
                                 (x':num->num->num) (j':num) (k:num) <
                                 (x':num->num->num) (i:num) (k:num))) [21]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "y:num->num->num")),3,7,9,15,14,16;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "SUC j")),3,7,9,15,14,21;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),3,7,9,13;
          !(i:num) (j:num).
              (i:num) < (j:num) /\
              ~(?(k:num).
                    (k:num) < (SUC:num->num) (n:num) /\
                    (x:num->num->num) (j:num) (k:num) <
                    (x:num->num->num) (i:num) (k:num))
              ==> (?(j':num).
                       !(x':num->num->num).
                           (!(i':num).
                                (i':num) < (j':num)
                                ==> (x':num->num->num) (i':num) =
                                    (x:num->num->num) (i':num))
                           ==> (?(i':num) (j'':num).
                                    (i':num) < (j'':num) /\
                                    ~(?(k:num).
                                          (k:num) <
                                          (SUC:num->num) (n:num) /\
                                          (x':num->num->num) (j'':num)
                                          (k:num) <
                                          (x':num->num->num) (i':num)
                                          (k:num)))) [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "i:num"; parse_term "j:num"]),3,7,9,12;
          ~(!(i:num) (j:num).
                (i:num) < (j:num)
                ==> (?(k:num).
                         (k:num) < (SUC:num->num) (n:num) /\
                         (x:num->num->num) (j:num) (k:num) <
                         (x:num->num->num) (i:num) (k:num)))
          ==> (?(j:num).
                   !(x':num->num->num).
                       (!(i:num).
                            (i:num) < (j:num)
                            ==> (x':num->num->num) (i:num) =
                                (x:num->num->num) (i:num))
                       ==> ~(!(i:num) (j':num).
                                 (i:num) < (j':num)
                                 ==> (?(k:num).
                                          (k:num) <
                                          (SUC:num->num) (n:num) /\
                                          (x':num->num->num) (j':num)
                                          (k:num) <
                                          (x':num->num->num) (i:num)
                                          (k:num)))) [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM; NOT_IMP; LEFT_IMP_EXISTS_THM]),3,7,9,22;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXPAND_TAC "bad"),3,7,9,23;
        (WF:((num->num)->(num->num)->bool)->bool)
        (\(_115014:num->num) (_115015:num->num).
             (_115014:num->num) (n:num) < (_115015:num->num) (n:num)) /\
        (!(x:num->num->num).
             ~(bad:num->(num->num->num)->bool) ((SUC:num->num) (n:num))
              (x:num->num->num)
             ==> (?(j:num).
                      !(x':num->num->num).
                          (!(i:num).
                               (i:num) < (j:num)
                               ==> (x':num->num->num) (i:num) =
                                   (x:num->num->num) (i:num))
                          ==> ~(bad:num->(num->num->num)->bool)
                               ((SUC:num->num) (n:num))
                               (x':num->num->num))) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),3,7,9,10,11;
        (WF:((num->num)->(num->num)->bool)->bool)
        (\(_115014:num->num) (_115015:num->num).
             (_115014:num->num) (n:num) < (_115015:num->num) (n:num)) /\
        (!(x:num->num->num).
             ~(bad:num->(num->num->num)->bool) ((SUC:num->num) (n:num))
              (x:num->num->num)
             ==> (?(j:num).
                      !(x':num->num->num).
                          (!(i:num).
                               (i:num) < (j:num)
                               ==> (x':num->num->num) (i:num) =
                                   (x:num->num->num) (i:num))
                          ==> ~(bad:num->(num->num->num)->bool)
                               ((SUC:num->num) (n:num))
                               (x':num->num->num))) /\
        (?(x:num->num->num).
             (bad:num->(num->num->num)->bool) ((SUC:num->num) (n:num))
             (x:num->num->num)) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),3,7,9,24;
        ?(x:num->num->num).
            (bad:num->(num->num->num)->bool) ((SUC:num->num) (n:num))
            (x:num->num->num) /\
            (!(y:num->num->num) (j:num).
                 (bad:num->(num->num->num)->bool)
                 ((SUC:num->num) (n:num))
                 (y:num->num->num) /\
                 (!(i:num).
                      (i:num) < (j:num)
                      ==> (y:num->num->num) (i:num) =
                          (x:num->num->num) (i:num))
                 ==> ~((y:num->num->num) (j:num) (n:num) <
                       (x:num->num->num) (j:num) (n:num))) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MINIMAL_BAD_SEQUENCE),3,7,9,25;
        ?(x:num->num->num).
            (bad:num->(num->num->num)->bool) ((SUC:num->num) (n:num))
            (x:num->num->num) /\
            (!(y:num->num->num) (j:num).
                 (bad:num->(num->num->num)->bool)
                 ((SUC:num->num) (n:num))
                 (y:num->num->num) /\
                 (!(i:num).
                      (i:num) < (j:num)
                      ==> (y:num->num->num) (i:num) =
                          (x:num->num->num) (i:num))
                 ==> (x:num->num->num) (j:num) (n:num) <=
                     (y:num->num->num) (j:num) (n:num)) [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [GSYM NOT_LT]),3,7,9,26;
        !(x:num->num->num).
            (!(y:num->num->num) (j:num).
                 (bad:num->(num->num->num)->bool)
                 ((SUC:num->num) (n:num))
                 (y:num->num->num) /\
                 (!(i:num).
                      (i:num) < (j:num)
                      ==> (y:num->num->num) (i:num) =
                          (x:num->num->num) (i:num))
                 ==> (x:num->num->num) (j:num) (n:num) <=
                     (y:num->num->num) (j:num) (n:num))
            ==> (bad:num->(num->num->num)->bool)
                ((SUC:num->num) (n:num))
                (x:num->num->num)
            ==> (F:bool) [28]
        proof
          let x be num->num->num;
          assume !(y:num->num->num) (j:num).
                     (bad:num->(num->num->num)->bool)
                     ((SUC:num->num) (n:num))
                     (y:num->num->num) /\
                     (!(i:num).
                          (i:num) < (j:num)
                          ==> (y:num->num->num) (i:num) =
                              (x:num->num->num) (i:num))
                     ==> (x:num->num->num) (j:num) (n:num) <=
                         (y:num->num->num) (j:num) (n:num) [29];
          assume (bad:num->(num->num->num)->bool)
                 ((SUC:num->num) (n:num))
                 (x:num->num->num) [30];
          ~(bad:num->(num->num->num)->bool) (n:num) (x:num->num->num) [31]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,7,9,30,29;
          !(j:num) (i:num).
              (i:num) < (j:num)
              ==> (?(k:num).
                       (k:num) < (n:num) /\
                       (x:num->num->num) (j:num) (k:num) <
                       (x:num->num->num) (i:num) (k:num)) [32]
          proof
            let j i be num;
            assume (i:num) < (j:num) [33];
            !(k:num).
                ((k:num) = (n:num) \/ (k:num) < (n:num)) /\
                (x:num->num->num) (j:num) (k:num) <
                (x:num->num->num) (i:num) (k:num)
                ==> (k:num) < (n:num) /\
                    (x:num->num->num) (j:num) (k:num) <
                    (x:num->num->num) (i:num) (k:num) [34]
            proof
              let k be num;
              (x:num->num->num) (j:num) (k:num) <
              (x:num->num->num) (i:num) (k:num)
              ==> (k:num) = (n:num)
              ==> (k:num) < (n:num) /\
                  (x:num->num->num) (j:num) (k:num) <
                  (x:num->num->num) (i:num) (k:num) [35]
              proof
                assume (x:num->num->num) (j:num) (k:num) <
                       (x:num->num->num) (i:num) (k:num) [36];
                assume (k:num) = (n:num) [37];
                (x:num->num->num) (j:num) (n:num) <
                (x:num->num->num) (i:num) (n:num)
                ==> (F:bool) [38]
                proof
                  assume (x:num->num->num) (j:num) (n:num) <
                         (x:num->num->num) (i:num) (n:num) [39];
                  !(j':num) (i':num).
                      (i':num) < (j':num) /\
                      ~(?(k:num).
                            (k:num) < (SUC:num->num) (n:num) /\
                            (if (j':num) < (i:num)
                             then (x:num->num->num) (j':num)
                             else (x:num->num->num)
                                  ((j:num) + (j':num) - (i:num)))
                            (k:num) <
                            (if (i':num) < (i:num)
                             then (x:num->num->num) (i':num)
                             else (x:num->num->num)
                                  ((j:num) + (i':num) - (i:num)))
                            (k:num))
                      ==> (?(i'':num) (j'':num).
                               (i'':num) < (j'':num) /\
                               ~(?(k:num).
                                     (k:num) < (SUC:num->num) (n:num) /\
                                     (x:num->num->num) (j'':num)
                                     (k:num) <
                                     (x:num->num->num) (i'':num)
                                     (k:num))) [40]
                  proof
                    let j' i' be num;
                    (i':num) < (i:num)
                    ==> (j':num) < (i:num)
                    ==> (i':num) < (j':num) /\
                        ~(?(k:num).
                              (k:num) < (SUC:num->num) (n:num) /\
                              (x:num->num->num) (j':num) (k:num) <
                              (x:num->num->num) (i':num) (k:num))
                    ==> (?(i'':num) (j:num).
                             (i'':num) < (j:num) /\
                             ~(?(k:num).
                                   (k:num) < (SUC:num->num) (n:num) /\
                                   (x:num->num->num) (j:num) (k:num) <
                                   (x:num->num->num) (i'':num) (k:num))) [41]
                    proof
                      assume (i':num) < (i:num) [42];
                      assume (j':num) < (i:num) [43];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [LT_TRANS;
  ARITH_RULE
    (parse_term
       "(a:num < i /\\ ~(b < i) /\\ i < j ==> a < j + b - i) /\\\n       (~(a < i) /\\ a < b /\\ i < j ==> j + a - i < j + b - i)")]),3,7,9,33,39,43,42;
                    ~((i':num) < (i:num))
                    ==> (j':num) < (i:num)
                    ==> (i':num) < (j':num) /\
                        ~(?(k:num).
                              (k:num) < (SUC:num->num) (n:num) /\
                              (x:num->num->num) (j':num) (k:num) <
                              (x:num->num->num)
                              ((j:num) + (i':num) - (i:num))
                              (k:num))
                    ==> (?(i'':num) (j'':num).
                             (i'':num) < (j'':num) /\
                             ~(?(k:num).
                                   (k:num) < (SUC:num->num) (n:num) /\
                                   (x:num->num->num) (j'':num) (k:num) <
                                   (x:num->num->num) (i'':num) (k:num))) [44]
                    proof
                      assume ~((i':num) < (i:num)) [45];
                      assume (j':num) < (i:num) [46];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [LT_TRANS;
  ARITH_RULE
    (parse_term
       "(a:num < i /\\ ~(b < i) /\\ i < j ==> a < j + b - i) /\\\n       (~(a < i) /\\ a < b /\\ i < j ==> j + a - i < j + b - i)")]),3,7,9,33,39,46,45;
                    (i':num) < (i:num)
                    ==> ~((j':num) < (i:num))
                    ==> (i':num) < (j':num) /\
                        ~(?(k:num).
                              (k:num) < (SUC:num->num) (n:num) /\
                              (x:num->num->num)
                              ((j:num) + (j':num) - (i:num))
                              (k:num) <
                              (x:num->num->num) (i':num) (k:num))
                    ==> (?(i'':num) (j'':num).
                             (i'':num) < (j'':num) /\
                             ~(?(k:num).
                                   (k:num) < (SUC:num->num) (n:num) /\
                                   (x:num->num->num) (j'':num) (k:num) <
                                   (x:num->num->num) (i'':num) (k:num))) [47]
                    proof
                      assume (i':num) < (i:num) [48];
                      assume ~((j':num) < (i:num)) [49];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [LT_TRANS;
  ARITH_RULE
    (parse_term
       "(a:num < i /\\ ~(b < i) /\\ i < j ==> a < j + b - i) /\\\n       (~(a < i) /\\ a < b /\\ i < j ==> j + a - i < j + b - i)")]),3,7,9,33,39,49,48;
                    ~((i':num) < (i:num))
                    ==> ~((j':num) < (i:num))
                    ==> (i':num) < (j':num) /\
                        ~(?(k:num).
                              (k:num) < (SUC:num->num) (n:num) /\
                              (x:num->num->num)
                              ((j:num) + (j':num) - (i:num))
                              (k:num) <
                              (x:num->num->num)
                              ((j:num) + (i':num) - (i:num))
                              (k:num))
                    ==> (?(i'':num) (j'':num).
                             (i'':num) < (j'':num) /\
                             ~(?(k:num).
                                   (k:num) < (SUC:num->num) (n:num) /\
                                   (x:num->num->num) (j'':num) (k:num) <
                                   (x:num->num->num) (i'':num) (k:num))) [50]
                    proof
                      assume ~((i':num) < (i:num)) [51];
                      assume ~((j':num) < (i:num)) [52];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [LT_TRANS;
  ARITH_RULE
    (parse_term
       "(a:num < i /\\ ~(b < i) /\\ i < j ==> a < j + b - i) /\\\n       (~(a < i) /\\ a < b /\\ i < j ==> j + a - i < j + b - i)")]),3,7,9,33,39,52,51;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 4 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),3,7,9,33,39,41,44,47,50;
                  !(i':num) (j':num).
                      (i':num) < (j':num) /\
                      ~(?(k:num).
                            (k:num) < (SUC:num->num) (n:num) /\
                            (if (j':num) < (i:num)
                             then (x:num->num->num) (j':num)
                             else (x:num->num->num)
                                  ((j:num) + (j':num) - (i:num)))
                            (k:num) <
                            (if (i':num) < (i:num)
                             then (x:num->num->num) (i':num)
                             else (x:num->num->num)
                                  ((j:num) + (i':num) - (i:num)))
                            (k:num))
                      ==> (?(i'':num) (j'':num).
                               (i'':num) < (j'':num) /\
                               ~(?(k:num).
                                     (k:num) < (SUC:num->num) (n:num) /\
                                     (x:num->num->num) (j'':num)
                                     (k:num) <
                                     (x:num->num->num) (i'':num)
                                     (k:num))) [53]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),3,7,9,33,39,40;
                  ~(!(i':num) (j':num).
                        (i':num) < (j':num)
                        ==> (?(k:num).
                                 (k:num) < (SUC:num->num) (n:num) /\
                                 (if (j':num) < (i:num)
                                  then (x:num->num->num) (j':num)
                                  else (x:num->num->num)
                                       ((j:num) + (j':num) - (i:num)))
                                 (k:num) <
                                 (if (i':num) < (i:num)
                                  then (x:num->num->num) (i':num)
                                  else (x:num->num->num)
                                       ((j:num) + (i':num) - (i:num)))
                                 (k:num)))
                  ==> ~(!(i':num) (j':num).
                            (i':num) < (j':num)
                            ==> (?(k:num).
                                     (k:num) < (SUC:num->num) (n:num) /\
                                     (x:num->num->num) (j':num) (k:num) <
                                     (x:num->num->num) (i':num) (k:num))) [54]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_FORALL_THM; NOT_IMP; LEFT_IMP_EXISTS_THM]),3,7,9,33,39,53;
                  ~(bad:num->(num->num->num)->bool)
                   ((SUC:num->num) (n:num))
                   (\(k:num).
                        if (k:num) < (i:num)
                        then (x:num->num->num) (k:num)
                        else (x:num->num->num)
                             ((j:num) + (k:num) - (i:num)))
                  ==> ~(bad:num->(num->num->num)->bool)
                       ((SUC:num->num) (n:num))
                       (x:num->num->num) [55]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXPAND_TAC "bad"),3,7,9,33,39,54;
                  (bad:num->(num->num->num)->bool)
                  ((SUC:num->num) (n:num))
                  (x:num->num->num)
                  ==> (bad:num->(num->num->num)->bool)
                      ((SUC:num->num) (n:num))
                      (\(k:num).
                           if (k:num) < (i:num)
                           then (x:num->num->num) (k:num)
                           else (x:num->num->num)
                                ((j:num) + (k:num) - (i:num))) [56]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM]),3,7,9,33,39,55;
                  (bad:num->(num->num->num)->bool)
                  ((SUC:num->num) (n:num))
                  (\(k:num).
                       if (k:num) < (i:num)
                       then (x:num->num->num) (k:num)
                       else (x:num->num->num)
                            ((j:num) + (k:num) - (i:num))) [57]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "bad (SUC n) (x:num->num->num):bool")),3,7,9,30,33,39,56;
                  (bad:num->(num->num->num)->bool)
                  ((SUC:num->num) (n:num))
                  (\(k:num).
                       if (k:num) < (i:num)
                       then (x:num->num->num) (k:num)
                       else (x:num->num->num)
                            ((j:num) + (k:num) - (i:num))) /\
                  (!(i':num).
                       (i':num) < (i:num)
                       ==> (if (i':num) < (i:num)
                            then (x:num->num->num) (i':num)
                            else (x:num->num->num)
                                 ((j:num) + (i':num) - (i:num))) =
                           (x:num->num->num) (i':num)) [58]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (SIMP_TAC []),3,7,9,30,33,39,57;
                  ((bad:num->(num->num->num)->bool)
                   ((SUC:num->num) (n:num))
                   (\(k:num).
                        if (k:num) < (i:num)
                        then (x:num->num->num) (k:num)
                        else (x:num->num->num)
                             ((j:num) + (k:num) - (i:num))) /\
                   (!(i':num).
                        (i':num) < (i:num)
                        ==> (\(k:num).
                                 if (k:num) < (i:num)
                                 then (x:num->num->num) (k:num)
                                 else (x:num->num->num)
                                      ((j:num) + (k:num) - (i:num)))
                            (i':num) =
                            (x:num->num->num) (i':num))
                   ==> (x:num->num->num) (i:num) (n:num) <=
                       (\(k:num).
                            if (k:num) < (i:num)
                            then (x:num->num->num) (k:num)
                            else (x:num->num->num)
                                 ((j:num) + (k:num) - (i:num)))
                       (i:num)
                       (n:num))
                  ==> (F:bool) [59]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_REFL; SUB_REFL; ADD_CLAUSES; NOT_IMP; NOT_LE]),3,7,9,30,33,39,58;
                  (!(j':num).
                       (bad:num->(num->num->num)->bool)
                       ((SUC:num->num) (n:num))
                       (\(k:num).
                            if (k:num) < (i:num)
                            then (x:num->num->num) (k:num)
                            else (x:num->num->num)
                                 ((j:num) + (k:num) - (i:num))) /\
                       (!(i':num).
                            (i':num) < (j':num)
                            ==> (\(k:num).
                                     if (k:num) < (i:num)
                                     then (x:num->num->num) (k:num)
                                     else (x:num->num->num)
                                          ((j:num) + (k:num) - (i:num)))
                                (i':num) =
                                (x:num->num->num) (i':num))
                       ==> (x:num->num->num) (j':num) (n:num) <=
                           (\(k:num).
                                if (k:num) < (i:num)
                                then (x:num->num->num) (k:num)
                                else (x:num->num->num)
                                     ((j:num) + (k:num) - (i:num)))
                           (j':num)
                           (n:num))
                  ==> (F:bool) [60]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "i:num")))),3,7,9,30,33,39,59;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPEC
        (parse_term
           "\\k. if k < i then (x:num->num->num) k else x (j + k - i)")))),3,7,9,30,29,33,39,60;
                (F:bool) [61]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),3,7,9,30,29,33,37,36,38;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_REFL]),3,7,9,30,29,33,37,36,61;
              (x:num->num->num) (j:num) (k:num) <
              (x:num->num->num) (i:num) (k:num)
              ==> (k:num) < (n:num)
              ==> (k:num) < (n:num) /\
                  (x:num->num->num) (j:num) (k:num) <
                  (x:num->num->num) (i:num) (k:num) [62]
              proof
                assume (x:num->num->num) (j:num) (k:num) <
                       (x:num->num->num) (i:num) (k:num) [63];
                assume (k:num) < (n:num) [64];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LT_REFL]),3,7,9,30,29,33,64,63;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (STRIP_TAC),3,7,9,30,29,33,35,62;
            (?(k:num).
                 ((k:num) = (n:num) \/ (k:num) < (n:num)) /\
                 (x:num->num->num) (j:num) (k:num) <
                 (x:num->num->num) (i:num) (k:num))
            ==> (?(k:num).
                     (k:num) < (n:num) /\
                     (x:num->num->num) (j:num) (k:num) <
                     (x:num->num->num) (i:num) (k:num)) [65]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),3,7,9,30,29,33,34;
            ((i:num) < (j:num)
             ==> (?(k:num).
                      (k:num) < (SUC:num->num) (n:num) /\
                      (x:num->num->num) (j:num) (k:num) <
                      (x:num->num->num) (i:num) (k:num)))
            ==> (?(k:num).
                     (k:num) < (n:num) /\
                     (x:num->num->num) (j:num) (k:num) <
                     (x:num->num->num) (i:num) (k:num)) [66]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT]),3,7,9,30,29,33,65;
            (!(i':num) (j':num).
                 (i':num) < (j':num)
                 ==> (?(k:num).
                          (k:num) < (SUC:num->num) (n:num) /\
                          (x:num->num->num) (j':num) (k:num) <
                          (x:num->num->num) (i':num) (k:num)))
            ==> (?(k:num).
                     (k:num) < (n:num) /\
                     (x:num->num->num) (j:num) (k:num) <
                     (x:num->num->num) (i:num) (k:num)) [67]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPECL [parse_term "i:num"; parse_term "j:num"]))),3,7,9,30,29,33,66;
            (bad:num->(num->num->num)->bool) ((SUC:num->num) (n:num))
            (x:num->num->num)
            ==> (?(k:num).
                     (k:num) < (n:num) /\
                     (x:num->num->num) (j:num) (k:num) <
                     (x:num->num->num) (i:num) (k:num)) [68]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXPAND_TAC "bad"),3,7,9,30,29,33,67;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (ASSUME (parse_term "bad (SUC n) (x:num->num->num):bool"))),3,7,9,30,29,33,68;
          !(i:num) (j:num).
              (i:num) < (j:num)
              ==> (?(k:num).
                       (k:num) < (n:num) /\
                       (x:num->num->num) (j:num) (k:num) <
                       (x:num->num->num) (i:num) (k:num)) [70]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "i:num"; parse_term "j:num"]),3,7,9,30,29,32;
          ~(!(i:num) (j:num).
                (i:num) < (j:num)
                ==> (?(k:num).
                         (k:num) < (n:num) /\
                         (x:num->num->num) (j:num) (k:num) <
                         (x:num->num->num) (i:num) (k:num)))
          ==> (F:bool) [71]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC []),3,7,9,30,29,70;
          ~(bad:num->(num->num->num)->bool) (n:num) (x:num->num->num)
          ==> (F:bool) [72]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXPAND_TAC "bad"),3,7,9,30,29,71;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(bad (n:num) (x:num->num->num))") MP_TAC),3,7,9,30,29,31,72;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?x. bad (SUC n) (x:num->num->num) /\\\n        !y j. bad (SUC n) y /\\ (!i. i < j ==> y i = x i)\n              ==> x j n <= y j n")
  STRIP_ASSUME_TAC),3,7,9,27,28;
      ~(?(x:num->num->num).
            (bad:num->(num->num->num)->bool) ((SUC:num->num) (n:num))
            (x:num->num->num)) [73]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),3,7,8;
      !(x:num->num->num).
          ~(bad:num->(num->num->num)->bool) ((SUC:num->num) (n:num))
           (x:num->num->num) [74]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM NOT_EXISTS_THM]),3,7,73;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),3,7,74;
    !(n:num) (x:num->num->num).
        ~(bad:num->(num->num->num)->bool) (n:num) (x:num->num->num) [75]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),3,5,6;
    (!(n:num) (x:num->num->num).
         ~(!(i:num) (j:num).
               (i:num) < (j:num)
               ==> (?(k:num).
                        (k:num) < (n:num) /\
                        (x:num->num->num) (j:num) (k:num) <
                        (x:num->num->num) (i:num) (k:num))))
    ==> (!(n:num) (x:num->num->num).
             ?(i:num) (j:num).
                 (i:num) < (j:num) /\
                 (!(k:num).
                      (k:num) < (n:num)
                      ==> (x:num->num->num) (i:num) (k:num) <=
                          (x:num->num->num) (j:num) (k:num))) [76]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [NOT_LT]),3;
    (!(n:num) (x:num->num->num).
         ~(bad:num->(num->num->num)->bool) (n:num) (x:num->num->num))
    ==> (!(n:num) (x:num->num->num).
             ?(i:num) (j:num).
                 (i:num) < (j:num) /\
                 (!(k:num).
                      (k:num) < (n:num)
                      ==> (x:num->num->num) (i:num) (k:num) <=
                          (x:num->num->num) (j:num) (k:num))) [77]
      by MIZ3_HOL_BRANCHES [""] 1 (EXPAND_TAC "bad"),3,76;
  qed
    by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "!n:num x:num->num->num. ~(bad n x)") MP_TAC),3,75,77;
qed
  by MIZ3_HOL_BRANCHES [] 1 (ABBREV_TAC
  (parse_term
     "bad = \\n x:num->num->num. !i j. i < j ==> ?k. k < n /\\ x j k < x i k")),2;
|miz}));;

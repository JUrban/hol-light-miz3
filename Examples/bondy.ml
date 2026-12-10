(* ========================================================================= *)
(* Bondy's theorem (first proof from Bollobas's "Combinatorics", page 4).    *)
(* ========================================================================= *)

let BONDY = Miz3_inline.prove
 (`!(X:A->bool) f n.
        1 <= n /\ X HAS_SIZE n /\ f HAS_SIZE n /\ (!s. s IN f ==> s SUBSET X)
        ==> ?x. x IN X /\ {s DIFF {x} | s IN f} HAS_SIZE n`,
  ("@binding:Examples/bondy.ml:5:4:BONDY:0", {miz|!(X:A->bool) (f:(A->bool)->bool) (n:num).
    1 <= (n:num) /\
    (X:A->bool) HAS_SIZE (n:num) /\
    (f:(A->bool)->bool) HAS_SIZE (n:num) /\
    (!(s:A->bool).
         (s:A->bool) IN (f:(A->bool)->bool)
         ==> (s:A->bool) SUBSET (X:A->bool))
    ==> (?(x:A).
             (x:A) IN (X:A->bool) /\
             {(s:A->bool) DIFF {(x:A)} | (s:A->bool) IN
                                         (f:(A->bool)->bool)} HAS_SIZE
             (n:num)) [1]
proof
  !(X:A->bool) (f:(A->bool)->bool) (n:num).
      (!(s:A->bool).
           (s:A->bool) IN (f:(A->bool)->bool)
           ==> (s:A->bool) SUBSET (X:A->bool))
      ==> (f:(A->bool)->bool) HAS_SIZE (n:num)
      ==> (X:A->bool) HAS_SIZE (n:num)
      ==> 1 <= (n:num)
      ==> (?(x:A).
               (x:A) IN (X:A->bool) /\
               {(s:A->bool) DIFF {(x:A)} | (s:A->bool) IN
                                           (f:(A->bool)->bool)} HAS_SIZE
               (n:num)) [2]
  proof
    let X be A->bool;
    let f be (A->bool)->bool;
    let n be num;
    assume !(s:A->bool).
               (s:A->bool) IN (f:(A->bool)->bool)
               ==> (s:A->bool) SUBSET (X:A->bool) [3];
    assume (f:(A->bool)->bool) HAS_SIZE (n:num) [4];
    assume (X:A->bool) HAS_SIZE (n:num) [5];
    assume 1 <= (n:num) [6];
    0 <= (n:num) - 1
    ==> 1 <=
        (CARD:((A->bool)->bool)->num)
        (if (f:(A->bool)->bool) = {} then {} else {{}}) [7]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [HAS_SIZE; CARD_EQ_0; CARD_SING; LE_REFL]),6,5,4,3;
    0 <= (n:num) - 1
    ==> 0 + 1 <=
        (CARD:((A->bool)->bool)->num)
        {{} | (s:A->bool) | (s:A->bool) IN (f:(A->bool)->bool)} [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [SIMPLE_IMAGE; IMAGE_CONST; ADD_CLAUSES]),6,5,4,3,7;
    0 <= (n:num) - 1
    ==> (?(d:A->bool).
             (d:A->bool) HAS_SIZE 0 /\
             (d:A->bool) SUBSET (X:A->bool) /\
             0 + 1 <=
             (CARD:((A->bool)->bool)->num)
             {(s:A->bool) INTER (d:A->bool) | (s:A->bool) IN
                                              (f:(A->bool)->bool)}) [9]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [HAS_SIZE_0; UNWIND_THM2; INTER_EMPTY; EMPTY_SUBSET]),6,5,4,3,8;
    (((!) :(num->bool)->bool)
     (\(m :num).
      ((((==>) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          ((((<=) :num->num->bool) (m :num))
           ((((-) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         (((?) :((A->bool)->bool)->bool)
          (\(d :A->bool).
           ((((/\) :bool->bool->bool)
             ((((HAS_SIZE) :(A->bool)->num->bool) (d :A->bool))
              (m :num)))
            ((((/\) :bool->bool->bool)
              ((((SUBSET) :(A->bool)->(A->bool)->bool) (d :A->bool))
               (X :A->bool)))
             ((((<=) :num->num->bool)
               ((((+) :num->num->num) (m :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              ((CARD :((A->bool)->bool)->num)
               ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                (\(v :A->bool).
                 (((?) :((A->bool)->bool)->bool)
                  (\(s :A->bool).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                      (v :A->bool))
                     ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                       (s :A->bool)) (f :(A->bool)->bool)))
                    ((((INTER) :(A->bool)->(A->bool)->A->bool)
                      (s :A->bool)) (d :A->bool)))))))))))))))
       ((((==>) :bool->bool->bool)
         ((((<=) :num->num->bool) ((SUC :num->num) (m :num)))
          ((((-) :num->num->num) (n :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        (((?) :((A->bool)->bool)->bool)
         (\(d :A->bool).
          ((((/\) :bool->bool->bool)
            ((((HAS_SIZE) :(A->bool)->num->bool) (d :A->bool))
             ((SUC :num->num) (m :num))))
           ((((/\) :bool->bool->bool)
             ((((SUBSET) :(A->bool)->(A->bool)->bool) (d :A->bool))
              (X :A->bool)))
            ((((<=) :num->num->bool)
              ((((+) :num->num->num) ((SUC :num->num) (m :num)))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             ((CARD :((A->bool)->bool)->num)
              ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
               (\(v :A->bool).
                (((?) :((A->bool)->bool)->bool)
                 (\(s :A->bool).
                  ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                     (v :A->bool))
                    ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                      (s :A->bool)) (f :(A->bool)->bool)))
                   ((((INTER) :(A->bool)->(A->bool)->A->bool)
                     (s :A->bool)) (d :A->bool))))))))))))))))) [10]
    proof
      let m be num;
      ((((==>) :bool->bool->bool)
        ((((<=) :num->num->bool) ((SUC :num->num) (m :num)))
         ((((-) :num->num->num) (n :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((((==>) :bool->bool->bool)
         ((((==>) :bool->bool->bool)
           ((((<=) :num->num->bool) (m :num))
            ((((-) :num->num->num) (n :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          (((?) :((A->bool)->bool)->bool)
           (\(d :A->bool).
            ((((/\) :bool->bool->bool)
              ((((HAS_SIZE) :(A->bool)->num->bool) (d :A->bool))
               (m :num)))
             ((((/\) :bool->bool->bool)
               ((((SUBSET) :(A->bool)->(A->bool)->bool) (d :A->bool))
                (X :A->bool)))
              ((((<=) :num->num->bool)
                ((((+) :num->num->num) (m :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               ((CARD :((A->bool)->bool)->num)
                ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                 (\(v :A->bool).
                  (((?) :((A->bool)->bool)->bool)
                   (\(s :A->bool).
                    ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                       (v :A->bool))
                      ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                        (s :A->bool)) (f :(A->bool)->bool)))
                     ((((INTER) :(A->bool)->(A->bool)->A->bool)
                       (s :A->bool)) (d :A->bool)))))))))))))))
        (((?) :((A->bool)->bool)->bool)
         (\(d :A->bool).
          ((((/\) :bool->bool->bool)
            ((((HAS_SIZE) :(A->bool)->num->bool) (d :A->bool))
             ((SUC :num->num) (m :num))))
           ((((/\) :bool->bool->bool)
             ((((SUBSET) :(A->bool)->(A->bool)->bool) (d :A->bool))
              (X :A->bool)))
            ((((<=) :num->num->bool)
              ((((+) :num->num->num) ((SUC :num->num) (m :num)))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
             ((CARD :((A->bool)->bool)->num)
              ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
               (\(v :A->bool).
                (((?) :((A->bool)->bool)->bool)
                 (\(s :A->bool).
                  ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                     (v :A->bool))
                    ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                      (s :A->bool)) (f :(A->bool)->bool)))
                   ((((INTER) :(A->bool)->(A->bool)->A->bool)
                     (s :A->bool)) (d :A->bool))))))))))))))) [11]
      proof
        assume (SUC:num->num) (m:num) <= (n:num) - 1 [12];
        (m:num) <= (n:num) - 1 [13]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,5,4,3,12;
        !(d:A->bool).
            (m:num) + 1 <=
            (CARD:((A->bool)->bool)->num)
            {(s:A->bool) INTER (d:A->bool) | (s:A->bool) IN
                                             (f:(A->bool)->bool)}
            ==> (d:A->bool) SUBSET (X:A->bool)
            ==> (d:A->bool) HAS_SIZE (m:num)
            ==> (?(d':A->bool).
                     (d':A->bool) HAS_SIZE (SUC:num->num) (m:num) /\
                     (d':A->bool) SUBSET (X:A->bool) /\
                     (SUC:num->num) (m:num) + 1 <=
                     (CARD:((A->bool)->bool)->num)
                     {(s:A->bool) INTER (d':A->bool) | 
                     (s:A->bool) IN
                     (f:(A->bool)->bool)}) [14]
        proof
          let d be A->bool;
          assume (m:num) + 1 <=
                 (CARD:((A->bool)->bool)->num)
                 {(s:A->bool) INTER (d:A->bool) | (s:A->bool) IN
                                                  (f:(A->bool)->bool)} [15];
          assume (d:A->bool) SUBSET (X:A->bool) [16];
          assume (d:A->bool) HAS_SIZE (m:num) [17];
          (m:num) + 1 <=
          (CARD:((A->bool)->bool)->num)
          {(s:A->bool) INTER (d:A->bool) | (s:A->bool) IN
                                           (f:(A->bool)->bool)}
          ==> (d:A->bool) SUBSET (X:A->bool)
          ==> (FINITE:(A->bool)->bool) (d:A->bool) /\
              (CARD:(A->bool)->num) (d:A->bool) = (m:num)
          ==> (SUC:num->num) (m:num) <= (n:num) - 1
          ==> (!(s:A->bool).
                   (s:A->bool) IN (f:(A->bool)->bool)
                   ==> (s:A->bool) SUBSET (X:A->bool))
          ==> (FINITE:((A->bool)->bool)->bool) (f:(A->bool)->bool) /\
              (CARD:((A->bool)->bool)->num) (f:(A->bool)->bool) =
              (n:num)
          ==> (FINITE:(A->bool)->bool) (X:A->bool) /\
              (CARD:(A->bool)->num) (X:A->bool) = (n:num)
          ==> (?(d':A->bool).
                   (d':A->bool) HAS_SIZE (SUC:num->num) (m:num) /\
                   (d':A->bool) SUBSET (X:A->bool) /\
                   (SUC:num->num) (m:num) + 1 <=
                   (CARD:((A->bool)->bool)->num)
                   {(s:A->bool) INTER (d':A->bool) | (s:A->bool) IN
                                                     (f:(A->bool)->bool)}) [18]
          proof
            assume (m:num) + 1 <=
                   (CARD:((A->bool)->bool)->num)
                   {(s:A->bool) INTER (d:A->bool) | (s:A->bool) IN
                                                    (f:(A->bool)->bool)} [19];
            assume (d:A->bool) SUBSET (X:A->bool) [20];
            assume (FINITE:(A->bool)->bool) (d:A->bool) /\
                   (CARD:(A->bool)->num) (d:A->bool) = (m:num) [21];
            assume (SUC:num->num) (m:num) <= (n:num) - 1 [22];
            assume !(s:A->bool).
                       (s:A->bool) IN (f:(A->bool)->bool)
                       ==> (s:A->bool) SUBSET (X:A->bool) [23];
            assume (FINITE:((A->bool)->bool)->bool) (f:(A->bool)->bool) /\
                   (CARD:((A->bool)->bool)->num) (f:(A->bool)->bool) =
                   (n:num) [24];
            assume (FINITE:(A->bool)->bool) (X:A->bool) /\
                   (CARD:(A->bool)->num) (X:A->bool) = (n:num) [25];
            (SUC:num->num) (m:num) + 1 <=
            (CARD:((A->bool)->bool)->num)
            {(s:A->bool) INTER (d:A->bool) | (s:A->bool) IN
                                             (f:(A->bool)->bool)}
            ==> (?(d':A->bool).
                     (d':A->bool) HAS_SIZE (SUC:num->num) (m:num) /\
                     (d':A->bool) SUBSET (X:A->bool) /\
                     (SUC:num->num) (m:num) + 1 <=
                     (CARD:((A->bool)->bool)->num)
                     {(s:A->bool) INTER (d':A->bool) | (s:A->bool) IN
                                                       (f:(A->bool)->bool)}) [26]
            proof
              assume (SUC:num->num) (m:num) + 1 <=
                     (CARD:((A->bool)->bool)->num)
                     {(s:A->bool) INTER (d:A->bool) | (s:A->bool) IN
                                                      (f:(A->bool)->bool)} [27];
              (d:A->bool) PSUBSET (X:A->bool) [28]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [PSUBSET; ARITH_RULE (parse_term "SUC m <= n - 1 ==> ~(m = n)")]),6,25,24,23,22,21,20,27;
              !(a:A).
                  ~((a:A) IN (d:A->bool))
                  ==> (a:A) IN (X:A->bool)
                  ==> (?(d':A->bool).
                           (d':A->bool) HAS_SIZE (SUC:num->num) (m:num) /\
                           (d':A->bool) SUBSET (X:A->bool) /\
                           (SUC:num->num) (m:num) + 1 <=
                           (CARD:((A->bool)->bool)->num)
                           {(s:A->bool) INTER (d':A->bool) | 
                           (s:A->bool) IN
                           (f:(A->bool)->bool)}) [29]
              proof
                let a be A;
                assume ~((a:A) IN (d:A->bool)) [30];
                assume (a:A) IN (X:A->bool) [31];
                (FINITE:((A->bool)->bool)->bool) (f:(A->bool)->bool) /\
                (!(x:A->bool) (y:A->bool).
                     (x:A->bool) IN (f:(A->bool)->bool) /\
                     (y:A->bool) IN (f:(A->bool)->bool) /\
                     (\(s:A->bool).
                          (s:A->bool) INTER (a:A) INSERT (d:A->bool))
                     (x:A->bool) =
                     (\(s:A->bool).
                          (s:A->bool) INTER (a:A) INSERT (d:A->bool))
                     (y:A->bool)
                     ==> (\(s:A->bool). (s:A->bool) INTER (d:A->bool))
                         (x:A->bool) =
                         (\(s:A->bool). (s:A->bool) INTER (d:A->bool))
                         (y:A->bool)) [32]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,25,24,23,22,21,20,27,31,30;
                (CARD:((A->bool)->bool)->num)
                ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                 (\(s:A->bool). (s:A->bool) INTER (d:A->bool))
                (f:(A->bool)->bool)) <=
                (CARD:((A->bool)->bool)->num)
                ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                 (\(s:A->bool).
                      (s:A->bool) INTER (a:A) INSERT (d:A->bool))
                (f:(A->bool)->bool)) [33]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_IMAGE_LE2),6,25,24,23,22,21,20,27,31,30,32;
                (CARD:((A->bool)->bool)->num)
                {(s:A->bool) INTER (d:A->bool) | (s:A->bool) IN
                                                 (f:(A->bool)->bool)} <=
                (CARD:((A->bool)->bool)->num)
                {(s:A->bool) INTER (a:A) INSERT (d:A->bool) | 
                (s:A->bool) IN
                (f:(A->bool)->bool)} [34]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SIMPLE_IMAGE]),6,25,24,23,22,21,20,27,31,30,33;
                ((((/\) :bool->bool->bool)
                  ((((<=) :num->num->bool)
                    ((((+) :num->num->num) ((SUC :num->num) (m :num)))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
                   ((CARD :((A->bool)->bool)->num)
                    ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                     (\(v :A->bool).
                      (((?) :((A->bool)->bool)->bool)
                       (\(s :A->bool).
                        ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                           (v :A->bool))
                          ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                            (s :A->bool)) (f :(A->bool)->bool)))
                         ((((INTER) :(A->bool)->(A->bool)->A->bool)
                           (s :A->bool)) (d :A->bool))))))))))
                 ((((<=) :num->num->bool)
                   ((CARD :((A->bool)->bool)->num)
                    ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                     (\(v :A->bool).
                      (((?) :((A->bool)->bool)->bool)
                       (\(s :A->bool).
                        ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                           (v :A->bool))
                          ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                            (s :A->bool)) (f :(A->bool)->bool)))
                         ((((INTER) :(A->bool)->(A->bool)->A->bool)
                           (s :A->bool)) (d :A->bool)))))))))
                  ((CARD :((A->bool)->bool)->num)
                   ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                    (\(v :A->bool).
                     (((?) :((A->bool)->bool)->bool)
                      (\(s :A->bool).
                       ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                          (v :A->bool))
                         ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                           (s :A->bool)) (f :(A->bool)->bool)))
                        ((((INTER) :(A->bool)->(A->bool)->A->bool)
                          (s :A->bool))
                         ((((INSERT) :A->(A->bool)->A->bool) (a :A))
                          (d :A->bool))))))))))) [35]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,25,24,23,22,21,20,27,31,30,34;
                (SUC:num->num) (m:num) + 1 <=
                (CARD:((A->bool)->bool)->num)
                {(s:A->bool) INTER (a:A) INSERT (d:A->bool) | 
                (s:A->bool) IN
                (f:(A->bool)->bool)} [36]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC LE_TRANS (parse_term "CARD {s INTER d:A->bool | s IN f}")),6,25,24,23,22,21,20,27,31,30,35;
                (a:A) INSERT (d:A->bool) HAS_SIZE
                (SUC:num->num) (m:num) /\
                (a:A) INSERT (d:A->bool) SUBSET (X:A->bool) /\
                (SUC:num->num) (m:num) + 1 <=
                (CARD:((A->bool)->bool)->num)
                {(s:A->bool) INTER (a:A) INSERT (d:A->bool) | 
                (s:A->bool) IN
                (f:(A->bool)->bool)} [37]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [HAS_SIZE; CARD_CLAUSES; INSERT_SUBSET; FINITE_INSERT]),6,25,24,23,22,21,20,27,31,30,36;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(a:A) INSERT d")),6,25,24,23,22,21,20,27,31,30,37;
              (?(a:A). (a:A) IN (X:A->bool) /\ ~((a:A) IN (d:A->bool)))
              ==> (?(d':A->bool).
                       (d':A->bool) HAS_SIZE (SUC:num->num) (m:num) /\
                       (d':A->bool) SUBSET (X:A->bool) /\
                       (SUC:num->num) (m:num) + 1 <=
                       (CARD:((A->bool)->bool)->num)
                       {(s:A->bool) INTER (d':A->bool) | (s:A->bool) IN
                                                         (f:(A->bool)->bool)}) [38]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "a:A") STRIP_ASSUME_TAC)),6,25,24,23,22,21,20,27,29;
              (d:A->bool) PSUBSET (X:A->bool)
              ==> (?(d':A->bool).
                       (d':A->bool) HAS_SIZE (SUC:num->num) (m:num) /\
                       (d':A->bool) SUBSET (X:A->bool) /\
                       (SUC:num->num) (m:num) + 1 <=
                       (CARD:((A->bool)->bool)->num)
                       {(s:A->bool) INTER (d':A->bool) | (s:A->bool) IN
                                                         (f:(A->bool)->bool)}) [39]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [PSUBSET_ALT]),6,25,24,23,22,21,20,27,38;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(d:A->bool) PSUBSET X") MP_TAC),6,25,24,23,22,21,20,27,28,39;
            (CARD:((A->bool)->bool)->num)
            {(s:A->bool) INTER (d:A->bool) | (s:A->bool) IN
                                             (f:(A->bool)->bool)} =
            (m:num) + 1
            ==> (?(d':A->bool).
                     (d':A->bool) HAS_SIZE (SUC:num->num) (m:num) /\
                     (d':A->bool) SUBSET (X:A->bool) /\
                     (SUC:num->num) (m:num) + 1 <=
                     (CARD:((A->bool)->bool)->num)
                     {(s:A->bool) INTER (d':A->bool) | (s:A->bool) IN
                                                       (f:(A->bool)->bool)}) [40]
            proof
              assume (CARD:((A->bool)->bool)->num)
                     {(s:A->bool) INTER (d:A->bool) | (s:A->bool) IN
                                                      (f:(A->bool)->bool)} =
                     (m:num) + 1 [41];
              !(t:A->bool) (u:A->bool).
                  ~((t:A->bool) IN (f:(A->bool)->bool) /\
                    (u:A->bool) IN (f:(A->bool)->bool) /\
                    (t:A->bool) INTER (d:A->bool) =
                    (u:A->bool) INTER (d:A->bool)
                    ==> (t:A->bool) = (u:A->bool))
                  ==> (?(d':A->bool).
                           (d':A->bool) HAS_SIZE (SUC:num->num) (m:num) /\
                           (d':A->bool) SUBSET (X:A->bool) /\
                           (SUC:num->num) (m:num) + 1 <=
                           (CARD:((A->bool)->bool)->num)
                           {(s:A->bool) INTER (d':A->bool) | 
                           (s:A->bool) IN
                           (f:(A->bool)->bool)}) [42]
              proof
                let t u be A->bool;
                ~((t:A->bool) = (u:A->bool))
                ==> (t:A->bool) INTER (d:A->bool) =
                    (u:A->bool) INTER (d:A->bool)
                ==> (u:A->bool) IN (f:(A->bool)->bool)
                ==> (t:A->bool) IN (f:(A->bool)->bool)
                ==> (?(d':A->bool).
                         (d':A->bool) HAS_SIZE (SUC:num->num) (m:num) /\
                         (d':A->bool) SUBSET (X:A->bool) /\
                         (SUC:num->num) (m:num) + 1 <=
                         (CARD:((A->bool)->bool)->num)
                         {(s:A->bool) INTER (d':A->bool) | (s:A->bool) IN
                                                           (f:(A->bool)->bool)}) [43]
                proof
                  assume ~((t:A->bool) = (u:A->bool)) [44];
                  assume (t:A->bool) INTER (d:A->bool) =
                         (u:A->bool) INTER (d:A->bool) [45];
                  assume (u:A->bool) IN (f:(A->bool)->bool) [46];
                  assume (t:A->bool) IN (f:(A->bool)->bool) [47];
                  ?(e:A).
                      (e:A) IN (X:A->bool) /\
                      ~(((e:A) IN (t:A->bool)) =
                        ((e:A) IN (u:A->bool))) [48]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,25,24,23,22,21,20,41,47,46,45,44;
                  !(e:A).
                      ~(((e:A) IN (t:A->bool)) =
                        ((e:A) IN (u:A->bool)))
                      ==> (e:A) IN (X:A->bool)
                      ==> (?(d:A->bool).
                               (d:A->bool) HAS_SIZE
                               (SUC:num->num) (m:num) /\
                               (d:A->bool) SUBSET (X:A->bool) /\
                               (SUC:num->num) (m:num) + 1 <=
                               (CARD:((A->bool)->bool)->num)
                               {(s:A->bool) INTER (d:A->bool) | 
                               (s:A->bool) IN
                               (f:(A->bool)->bool)}) [49]
                  proof
                    let e be A;
                    assume ~(((e:A) IN (t:A->bool)) =
                             ((e:A) IN (u:A->bool))) [50];
                    assume (e:A) IN (X:A->bool) [51];
                    (e:A) IN (d:A->bool)
                    ==> (m:num) = (SUC:num->num) (m:num) [52]
                    proof
                      assume (e:A) IN (d:A->bool) [53];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,25,24,23,22,21,20,41,47,46,45,44,51,50,53;
                    ~((e:A) IN (d:A->bool))
                    ==> (SUC:num->num) (m:num) = (SUC:num->num) (m:num) [54]
                    proof
                      assume ~((e:A) IN (d:A->bool)) [55];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,25,24,23,22,21,20,41,47,46,45,44,51,50,55;
                    (if (e:A) IN (d:A->bool)
                     then (m:num)
                     else (SUC:num->num) (m:num)) =
                    (SUC:num->num) (m:num) [56]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,25,24,23,22,21,20,41,47,46,45,44,51,50,52,54;
                    !(x:A->bool) (y:A->bool).
                        (x:A->bool) IN (f:(A->bool)->bool) /\
                        (y:A->bool) IN (f:(A->bool)->bool) /\
                        (x:A->bool) INTER (e:A) INSERT (d:A->bool) =
                        (y:A->bool) INTER (e:A) INSERT (d:A->bool)
                        ==> (x:A->bool) INTER (d:A->bool) =
                            (y:A->bool) INTER (d:A->bool) [57]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,25,24,23,22,21,20,47,46,45,44,51,50;
                    ((t:A->bool) IN (f:(A->bool)->bool) /\
                     (u:A->bool) IN (f:(A->bool)->bool) /\
                     (t:A->bool) INTER (d:A->bool) =
                     (u:A->bool) INTER (d:A->bool)
                     ==> (t:A->bool) INTER (e:A) INSERT (d:A->bool) =
                         (u:A->bool) INTER (e:A) INSERT (d:A->bool))
                    ==> (F:bool) [58]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,25,24,23,22,21,20,47,46,45,44,51,50;
                    ~(!(x:A->bool) (y:A->bool).
                          (x:A->bool) IN (f:(A->bool)->bool) /\
                          (y:A->bool) IN (f:(A->bool)->bool) /\
                          (x:A->bool) INTER (d:A->bool) =
                          (y:A->bool) INTER (d:A->bool)
                          ==> (x:A->bool) INTER
                              (e:A) INSERT (d:A->bool) =
                              (y:A->bool) INTER
                              (e:A) INSERT (d:A->bool)) [59]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (SPECL [parse_term "t:A->bool"; parse_term "u:A->bool"]))),6,25,24,23,22,21,20,47,46,45,44,51,50,58;
                    (!(x:A->bool) (y:A->bool).
                         (x:A->bool) IN (f:(A->bool)->bool) /\
                         (y:A->bool) IN (f:(A->bool)->bool) /\
                         (x:A->bool) INTER (e:A) INSERT (d:A->bool) =
                         (y:A->bool) INTER (e:A) INSERT (d:A->bool)
                         ==> (x:A->bool) INTER (d:A->bool) =
                             (y:A->bool) INTER (d:A->bool)) /\
                    ~(!(x:A->bool) (y:A->bool).
                          (x:A->bool) IN (f:(A->bool)->bool) /\
                          (y:A->bool) IN (f:(A->bool)->bool) /\
                          (x:A->bool) INTER (d:A->bool) =
                          (y:A->bool) INTER (d:A->bool)
                          ==> (x:A->bool) INTER
                              (e:A) INSERT (d:A->bool) =
                              (y:A->bool) INTER
                              (e:A) INSERT (d:A->bool)) [60]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,25,24,23,22,21,20,47,46,45,44,51,50,57,59;
                    (FINITE:((A->bool)->bool)->bool)
                    (f:(A->bool)->bool) /\
                    (!(x:A->bool) (y:A->bool).
                         (x:A->bool) IN (f:(A->bool)->bool) /\
                         (y:A->bool) IN (f:(A->bool)->bool) /\
                         (\(s:A->bool).
                              (s:A->bool) INTER
                              (e:A) INSERT (d:A->bool))
                         (x:A->bool) =
                         (\(s:A->bool).
                              (s:A->bool) INTER
                              (e:A) INSERT (d:A->bool))
                         (y:A->bool)
                         ==> (\(s:A->bool).
                                  (s:A->bool) INTER (d:A->bool))
                             (x:A->bool) =
                             (\(s:A->bool).
                                  (s:A->bool) INTER (d:A->bool))
                             (y:A->bool)) /\
                    ~(!(x:A->bool) (y:A->bool).
                          (x:A->bool) IN (f:(A->bool)->bool) /\
                          (y:A->bool) IN (f:(A->bool)->bool) /\
                          (\(s:A->bool). (s:A->bool) INTER (d:A->bool))
                          (x:A->bool) =
                          (\(s:A->bool). (s:A->bool) INTER (d:A->bool))
                          (y:A->bool)
                          ==> (\(s:A->bool).
                                   (s:A->bool) INTER
                                   (e:A) INSERT (d:A->bool))
                              (x:A->bool) =
                              (\(s:A->bool).
                                   (s:A->bool) INTER
                                   (e:A) INSERT (d:A->bool))
                              (y:A->bool)) [61]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,25,24,23,22,21,20,47,46,45,44,51,50,60;
                    (CARD:((A->bool)->bool)->num)
                    ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                     (\(s:A->bool). (s:A->bool) INTER (d:A->bool))
                    (f:(A->bool)->bool)) <
                    (CARD:((A->bool)->bool)->num)
                    ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                     (\(s:A->bool).
                          (s:A->bool) INTER (e:A) INSERT (d:A->bool))
                    (f:(A->bool)->bool)) [62]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_IMAGE_LT2),6,25,24,23,22,21,20,47,46,45,44,51,50,61;
                    (CARD:((A->bool)->bool)->num)
                    {(s:A->bool) INTER (d:A->bool) | (s:A->bool) IN
                                                     (f:(A->bool)->bool)} <
                    (CARD:((A->bool)->bool)->num)
                    {(s:A->bool) INTER (e:A) INSERT (d:A->bool) | 
                    (s:A->bool) IN
                    (f:(A->bool)->bool)} [63]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SIMPLE_IMAGE]),6,25,24,23,22,21,20,47,46,45,44,51,50,62;
                    (SUC:num->num) (m:num) + 1 <=
                    (CARD:((A->bool)->bool)->num)
                    {(s:A->bool) INTER (e:A) INSERT (d:A->bool) | 
                    (s:A->bool) IN
                    (f:(A->bool)->bool)} [64]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MATCH_MP_TAC
     (MATCH_MP
        (ARITH_RULE (parse_term "x = m + 1 ==> x < y ==> SUC m + 1 <= y"))))),6,25,24,23,22,21,20,41,47,46,45,44,51,50,63;
                    (if (e:A) IN (d:A->bool)
                     then (m:num)
                     else (SUC:num->num) (m:num)) =
                    (SUC:num->num) (m:num) /\
                    (SUC:num->num) (m:num) + 1 <=
                    (CARD:((A->bool)->bool)->num)
                    {(s:A->bool) INTER (e:A) INSERT (d:A->bool) | 
                    (s:A->bool) IN
                    (f:(A->bool)->bool)} [65]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,25,24,23,22,21,20,41,47,46,45,44,51,50,56,64;
                    (e:A) INSERT (d:A->bool) HAS_SIZE
                    (SUC:num->num) (m:num) /\
                    (e:A) INSERT (d:A->bool) SUBSET (X:A->bool) /\
                    (SUC:num->num) (m:num) + 1 <=
                    (CARD:((A->bool)->bool)->num)
                    {(s:A->bool) INTER (e:A) INSERT (d:A->bool) | 
                    (s:A->bool) IN
                    (f:(A->bool)->bool)} [66]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [HAS_SIZE; CARD_CLAUSES; INSERT_SUBSET; FINITE_INSERT]),6,25,24,23,22,21,20,41,47,46,45,44,51,50,65;
                    ?(d:A->bool).
                        (d:A->bool) HAS_SIZE (SUC:num->num) (m:num) /\
                        (d:A->bool) SUBSET (X:A->bool) /\
                        (SUC:num->num) (m:num) + 1 <=
                        (CARD:((A->bool)->bool)->num)
                        {(s:A->bool) INTER (d:A->bool) | (s:A->bool) IN
                                                         (f:(A->bool)->bool)} [67]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(e:A) INSERT d")),6,25,24,23,22,21,20,41,47,46,45,44,51,50,66;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,25,24,23,22,21,20,41,47,46,45,44,51,50,67;
                qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?e:A. e IN X /\\ ~(e IN t <=> e IN u)")
  STRIP_ASSUME_TAC),6,25,24,23,22,21,20,41,47,46,45,44,48,49;
                ((t:A->bool) IN (f:(A->bool)->bool) /\
                 (u:A->bool) IN (f:(A->bool)->bool) /\
                 (t:A->bool) INTER (d:A->bool) =
                 (u:A->bool) INTER (d:A->bool)) /\
                ~((t:A->bool) = (u:A->bool))
                ==> (?(d':A->bool).
                         (d':A->bool) HAS_SIZE (SUC:num->num) (m:num) /\
                         (d':A->bool) SUBSET (X:A->bool) /\
                         (SUC:num->num) (m:num) + 1 <=
                         (CARD:((A->bool)->bool)->num)
                         {(s:A->bool) INTER (d':A->bool) | (s:A->bool) IN
                                                           (f:(A->bool)->bool)}) [68]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,25,24,23,22,21,20,41,43;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP]),6,25,24,23,22,21,20,41,68;
              !(x:A->bool) (y:A->bool).
                  ~((x:A->bool) IN (f:(A->bool)->bool) /\
                    (y:A->bool) IN (f:(A->bool)->bool) /\
                    (x:A->bool) INTER (d:A->bool) =
                    (y:A->bool) INTER (d:A->bool)
                    ==> (x:A->bool) = (y:A->bool))
                  ==> (?(d':A->bool).
                           (d':A->bool) HAS_SIZE (SUC:num->num) (m:num) /\
                           (d':A->bool) SUBSET (X:A->bool) /\
                           (SUC:num->num) (m:num) + 1 <=
                           (CARD:((A->bool)->bool)->num)
                           {(s:A->bool) INTER (d':A->bool) | 
                           (s:A->bool) IN
                           (f:(A->bool)->bool)}) [69]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "t:A->bool"; parse_term "u:A->bool"]),6,25,24,23,22,21,20,41,42;
              ((FINITE:((A->bool)->bool)->bool) (f:(A->bool)->bool)
               ==> ((CARD:((A->bool)->bool)->num)
                    ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                     (\(s:A->bool). (s:A->bool) INTER (d:A->bool))
                    (f:(A->bool)->bool)) =
                    (CARD:((A->bool)->bool)->num) (f:(A->bool)->bool)) =
                   (!(x:A->bool) (y:A->bool).
                        (x:A->bool) IN (f:(A->bool)->bool) /\
                        (y:A->bool) IN (f:(A->bool)->bool) /\
                        (\(s:A->bool). (s:A->bool) INTER (d:A->bool))
                        (x:A->bool) =
                        (\(s:A->bool). (s:A->bool) INTER (d:A->bool))
                        (y:A->bool)
                        ==> (x:A->bool) = (y:A->bool)))
              ==> (?(d':A->bool).
                       (d':A->bool) HAS_SIZE (SUC:num->num) (m:num) /\
                       (d':A->bool) SUBSET (X:A->bool) /\
                       (SUC:num->num) (m:num) + 1 <=
                       (CARD:((A->bool)->bool)->num)
                       {(s:A->bool) INTER (d':A->bool) | (s:A->bool) IN
                                                         (f:(A->bool)->bool)}) [70]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM SIMPLE_IMAGE;
  LEFT_IMP_EXISTS_THM;
  NOT_FORALL_THM;
  ARITH_RULE (parse_term "SUC m <= n - 1 ==> ~(m + 1 = n)")]),6,25,24,23,22,21,20,41,69;
              ?(d:A->bool).
                  (d:A->bool) HAS_SIZE (SUC:num->num) (m:num) /\
                  (d:A->bool) SUBSET (X:A->bool) /\
                  (SUC:num->num) (m:num) + 1 <=
                  (CARD:((A->bool)->bool)->num)
                  {(s:A->bool) INTER (d:A->bool) | (s:A->bool) IN
                                                   (f:(A->bool)->bool)} [71] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\s:A->bool. s INTER d"; parse_term "f:(A->bool)->bool"]
     CARD_IMAGE_EQ_INJ)),6,25,24,23,22,21,20,41,70;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,25,24,23,22,21,20,41,71;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM
  ((o) DISJ_CASES_TAC
     (MATCH_MP
        (ARITH_RULE
           (parse_term "m + 1 <= n ==> SUC m + 1 <= n \\/ n = m + 1"))))),6,25,24,23,22,21,20,19,26,40;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [HAS_SIZE])),6,5,4,3,12,17,16,15,18;
        ((((==>) :bool->bool->bool)
          (((?) :((A->bool)->bool)->bool)
           (\(d :A->bool).
            ((((/\) :bool->bool->bool)
              ((((HAS_SIZE) :(A->bool)->num->bool) (d :A->bool))
               (m :num)))
             ((((/\) :bool->bool->bool)
               ((((SUBSET) :(A->bool)->(A->bool)->bool) (d :A->bool))
                (X :A->bool)))
              ((((<=) :num->num->bool)
                ((((+) :num->num->num) (m :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               ((CARD :((A->bool)->bool)->num)
                ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                 (\(v :A->bool).
                  (((?) :((A->bool)->bool)->bool)
                   (\(s :A->bool).
                    ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                       (v :A->bool))
                      ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                        (s :A->bool)) (f :(A->bool)->bool)))
                     ((((INTER) :(A->bool)->(A->bool)->A->bool)
                       (s :A->bool)) (d :A->bool))))))))))))))
         (((?) :((A->bool)->bool)->bool)
          (\(d :A->bool).
           ((((/\) :bool->bool->bool)
             ((((HAS_SIZE) :(A->bool)->num->bool) (d :A->bool))
              ((SUC :num->num) (m :num))))
            ((((/\) :bool->bool->bool)
              ((((SUBSET) :(A->bool)->(A->bool)->bool) (d :A->bool))
               (X :A->bool)))
             ((((<=) :num->num->bool)
               ((((+) :num->num->num) ((SUC :num->num) (m :num)))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              ((CARD :((A->bool)->bool)->num)
               ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                (\(v :A->bool).
                 (((?) :((A->bool)->bool)->bool)
                  (\(s :A->bool).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                      (v :A->bool))
                     ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                       (s :A->bool)) (f :(A->bool)->bool)))
                    ((((INTER) :(A->bool)->(A->bool)->A->bool)
                      (s :A->bool)) (d :A->bool)))))))))))))) [72]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:A->bool") STRIP_ASSUME_TAC)),6,5,4,3,12,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ANTS_TAC),6,5,4,3,12,13,72;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (fun th -> then_ DISCH_TAC (MP_TAC th))),6,5,4,3,11;
    ((((/\) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        ((((<=) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
         ((((-) :num->num->num) (n :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       (((?) :((A->bool)->bool)->bool)
        (\(d :A->bool).
         ((((/\) :bool->bool->bool)
           ((((HAS_SIZE) :(A->bool)->num->bool) (d :A->bool))
            ((NUMERAL :num->num) (_0 :num))))
          ((((/\) :bool->bool->bool)
            ((((SUBSET) :(A->bool)->(A->bool)->bool) (d :A->bool))
             (X :A->bool)))
           ((((<=) :num->num->bool)
             ((((+) :num->num->num) ((NUMERAL :num->num) (_0 :num)))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
            ((CARD :((A->bool)->bool)->num)
             ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
              (\(v :A->bool).
               (((?) :((A->bool)->bool)->bool)
                (\(s :A->bool).
                 ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                    (v :A->bool))
                   ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                     (s :A->bool)) (f :(A->bool)->bool)))
                  ((((INTER) :(A->bool)->(A->bool)->A->bool)
                    (s :A->bool)) (d :A->bool)))))))))))))))
     (((!) :(num->bool)->bool)
      (\(m :num).
       ((((==>) :bool->bool->bool)
         ((((==>) :bool->bool->bool)
           ((((<=) :num->num->bool) (m :num))
            ((((-) :num->num->num) (n :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          (((?) :((A->bool)->bool)->bool)
           (\(d :A->bool).
            ((((/\) :bool->bool->bool)
              ((((HAS_SIZE) :(A->bool)->num->bool) (d :A->bool))
               (m :num)))
             ((((/\) :bool->bool->bool)
               ((((SUBSET) :(A->bool)->(A->bool)->bool) (d :A->bool))
                (X :A->bool)))
              ((((<=) :num->num->bool)
                ((((+) :num->num->num) (m :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
               ((CARD :((A->bool)->bool)->num)
                ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                 (\(v :A->bool).
                  (((?) :((A->bool)->bool)->bool)
                   (\(s :A->bool).
                    ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                       (v :A->bool))
                      ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                        (s :A->bool)) (f :(A->bool)->bool)))
                     ((((INTER) :(A->bool)->(A->bool)->A->bool)
                       (s :A->bool)) (d :A->bool)))))))))))))))
        ((((==>) :bool->bool->bool)
          ((((<=) :num->num->bool) ((SUC :num->num) (m :num)))
           ((((-) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         (((?) :((A->bool)->bool)->bool)
          (\(d :A->bool).
           ((((/\) :bool->bool->bool)
             ((((HAS_SIZE) :(A->bool)->num->bool) (d :A->bool))
              ((SUC :num->num) (m :num))))
            ((((/\) :bool->bool->bool)
              ((((SUBSET) :(A->bool)->(A->bool)->bool) (d :A->bool))
               (X :A->bool)))
             ((((<=) :num->num->bool)
               ((((+) :num->num->num) ((SUC :num->num) (m :num)))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
              ((CARD :((A->bool)->bool)->num)
               ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                (\(v :A->bool).
                 (((?) :((A->bool)->bool)->bool)
                  (\(s :A->bool).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                      (v :A->bool))
                     ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                       (s :A->bool)) (f :(A->bool)->bool)))
                    ((((INTER) :(A->bool)->(A->bool)->A->bool)
                      (s :A->bool)) (d :A->bool)))))))))))))))))) [73]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,3,9,10;
    !(m:num).
        (m:num) <= (n:num) - 1
        ==> (?(d:A->bool).
                 (d:A->bool) HAS_SIZE (m:num) /\
                 (d:A->bool) SUBSET (X:A->bool) /\
                 (m:num) + 1 <=
                 (CARD:((A->bool)->bool)->num)
                 {(s:A->bool) INTER (d:A->bool) | 
                 (s:A->bool) IN
                 (f:(A->bool)->bool)}) [74]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC num_INDUCTION),6,5,4,3,73;
    !(m:num).
        (m:num) <= (n:num) - 1
        ==> (?(d:A->bool).
                 (d:A->bool) HAS_SIZE (m:num) /\
                 (d:A->bool) SUBSET (X:A->bool) /\
                 (CARD:((A->bool)->bool)->num)
                 {(s:A->bool) INTER (d:A->bool) | 
                 (s:A->bool) IN
                 (f:(A->bool)->bool)} >=
                 (m:num) + 1) [75]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GE]),6,5,4,3,74;
    !(d:A->bool).
        (n:num) <=
        (CARD:((A->bool)->bool)->num)
        {(s:A->bool) INTER (d:A->bool) | (s:A->bool) IN
                                         (f:(A->bool)->bool)}
        ==> (d:A->bool) SUBSET (X:A->bool)
        ==> (d:A->bool) HAS_SIZE (n:num) - 1
        ==> (?(x:A).
                 (x:A) IN (X:A->bool) /\
                 {(s:A->bool) DIFF {(x:A)} | (s:A->bool) IN
                                             (f:(A->bool)->bool)} HAS_SIZE
                 (n:num)) [76]
    proof
      let d be A->bool;
      assume (n:num) <=
             (CARD:((A->bool)->bool)->num)
             {(s:A->bool) INTER (d:A->bool) | (s:A->bool) IN
                                              (f:(A->bool)->bool)} [77];
      assume (d:A->bool) SUBSET (X:A->bool) [78];
      assume (d:A->bool) HAS_SIZE (n:num) - 1 [79];
      (n:num) <=
      (CARD:((A->bool)->bool)->num)
      {(s:A->bool) INTER (d:A->bool) | (s:A->bool) IN
                                       (f:(A->bool)->bool)}
      ==> (d:A->bool) SUBSET (X:A->bool)
      ==> (FINITE:(A->bool)->bool) (d:A->bool) /\
          (CARD:(A->bool)->num) (d:A->bool) = (n:num) - 1
      ==> (!(s:A->bool).
               (s:A->bool) IN (f:(A->bool)->bool)
               ==> (s:A->bool) SUBSET (X:A->bool))
      ==> (FINITE:((A->bool)->bool)->bool) (f:(A->bool)->bool) /\
          (CARD:((A->bool)->bool)->num) (f:(A->bool)->bool) = (n:num)
      ==> (FINITE:(A->bool)->bool) (X:A->bool) /\
          (CARD:(A->bool)->num) (X:A->bool) = (n:num)
      ==> (?(x:A).
               (x:A) IN (X:A->bool) /\
               {(s:A->bool) DIFF {(x:A)} | (s:A->bool) IN
                                           (f:(A->bool)->bool)} HAS_SIZE
               (n:num)) [80]
      proof
        assume (n:num) <=
               (CARD:((A->bool)->bool)->num)
               {(s:A->bool) INTER (d:A->bool) | (s:A->bool) IN
                                                (f:(A->bool)->bool)} [81];
        assume (d:A->bool) SUBSET (X:A->bool) [82];
        assume (FINITE:(A->bool)->bool) (d:A->bool) /\
               (CARD:(A->bool)->num) (d:A->bool) = (n:num) - 1 [83];
        assume !(s:A->bool).
                   (s:A->bool) IN (f:(A->bool)->bool)
                   ==> (s:A->bool) SUBSET (X:A->bool) [84];
        assume (FINITE:((A->bool)->bool)->bool) (f:(A->bool)->bool) /\
               (CARD:((A->bool)->bool)->num) (f:(A->bool)->bool) =
               (n:num) [85];
        assume (FINITE:(A->bool)->bool) (X:A->bool) /\
               (CARD:(A->bool)->num) (X:A->bool) = (n:num) [86];
        (d:A->bool) PSUBSET (X:A->bool) [87]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PSUBSET; ARITH_RULE (parse_term "1 <= n ==> ~(n - 1 = n)")]),6,86,85,84,83,82,81;
        !(a:A).
            (a:A) IN (X:A->bool) /\ ~((a:A) IN (d:A->bool))
            ==> (a:A) IN (X:A->bool) /\
                {(s:A->bool) DIFF {(a:A)} | (s:A->bool) IN
                                            (f:(A->bool)->bool)} HAS_SIZE
                (n:num) [88]
        proof
          let a be A;
          ~((a:A) IN (d:A->bool))
          ==> (a:A) IN (X:A->bool)
          ==> (a:A) IN (X:A->bool) /\
              {(s:A->bool) DIFF {(a:A)} | (s:A->bool) IN
                                          (f:(A->bool)->bool)} HAS_SIZE
              (n:num) [89]
          proof
            assume ~((a:A) IN (d:A->bool)) [90];
            assume (a:A) IN (X:A->bool) [91];
            (SUC:num->num) ((n:num) - 1) = (n:num) [92]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_ARITH_TAC),6,86,85,84,83,82,81,91,90;
            (FINITE:(A->bool)->bool) (X:A->bool) /\
            (a:A) INSERT (d:A->bool) SUBSET (X:A->bool) /\
            (CARD:(A->bool)->num) ((a:A) INSERT (d:A->bool)) =
            (CARD:(A->bool)->num) (X:A->bool) [93]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_CLAUSES; INSERT_SUBSET]),6,86,85,84,83,82,81,91,90,92;
            (a:A) INSERT (d:A->bool) = (X:A->bool) [94]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_SUBSET_EQ),6,86,85,84,83,82,81,91,90,93;
            (d:A->bool) = (X:A->bool) DELETE (a:A) [95]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [SET_RULE
     (parse_term
        "a IN X ==> (d = X DELETE a <=> ~(a IN d) /\\ a INSERT d = X)")]),6,86,85,84,83,82,81,91,90,94;
            ~((a:A) IN (X:A->bool) DELETE (a:A))
            ==> (a:A) IN (X:A->bool)
            ==> (n:num) <=
                (CARD:((A->bool)->bool)->num)
                {(s:A->bool) INTER (X:A->bool) DELETE (a:A) | 
                (s:A->bool) IN
                (f:(A->bool)->bool)}
            ==> (X:A->bool) DELETE (a:A) SUBSET (X:A->bool)
            ==> (FINITE:(A->bool)->bool) ((X:A->bool) DELETE (a:A)) /\
                (CARD:(A->bool)->num) ((X:A->bool) DELETE (a:A)) =
                (n:num) - 1
            ==> (a:A) IN (X:A->bool) /\
                {(s:A->bool) DIFF {(a:A)} | (s:A->bool) IN
                                            (f:(A->bool)->bool)} HAS_SIZE
                (n:num) [96]
            proof
              assume ~((a:A) IN (X:A->bool) DELETE (a:A)) [97];
              assume (a:A) IN (X:A->bool) [98];
              assume (n:num) <=
                     (CARD:((A->bool)->bool)->num)
                     {(s:A->bool) INTER (X:A->bool) DELETE (a:A) | 
                     (s:A->bool) IN
                     (f:(A->bool)->bool)} [99];
              assume (X:A->bool) DELETE (a:A) SUBSET (X:A->bool) [100];
              assume (FINITE:(A->bool)->bool)
                     ((X:A->bool) DELETE (a:A)) /\
                     (CARD:(A->bool)->num) ((X:A->bool) DELETE (a:A)) =
                     (n:num) - 1 [101];
              (CARD:((A->bool)->bool)->num)
              ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
               (\(s:A->bool). (s:A->bool) DIFF {(a:A)})
              (f:(A->bool)->bool)) <=
              (n:num) [102]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [CARD_IMAGE_LE]),6,86,85,84,101,100,99,98,97;
              !(x:A->bool).
                  (x:A->bool) IN (f:(A->bool)->bool)
                  ==> (\(s:A->bool).
                           (s:A->bool) INTER (X:A->bool) DELETE (a:A))
                      (x:A->bool) =
                      (\(s:A->bool). (s:A->bool) DIFF {(a:A)})
                      (x:A->bool) [103]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,86,85,84,101,100,99,98,97;
              (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
              (\(s:A->bool).
                   (s:A->bool) INTER (X:A->bool) DELETE (a:A))
              (f:(A->bool)->bool) =
              (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
              (\(s:A->bool). (s:A->bool) DIFF {(a:A)})
              (f:(A->bool)->bool) [104]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC IMAGE_EQ),6,86,85,84,101,100,99,98,97,103;
              {(s:A->bool) INTER (X:A->bool) DELETE (a:A) | 
              (s:A->bool) IN
              (f:(A->bool)->bool)} =
              (IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
              (\(s:A->bool). (s:A->bool) DIFF {(a:A)})
              (f:(A->bool)->bool) [105]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [SIMPLE_IMAGE]),6,86,85,84,101,100,99,98,97,104;
              (CARD:((A->bool)->bool)->num)
              {(s:A->bool) INTER (X:A->bool) DELETE (a:A) | 
              (s:A->bool) IN
              (f:(A->bool)->bool)} =
              (CARD:((A->bool)->bool)->num)
              ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
               (\(s:A->bool). (s:A->bool) DIFF {(a:A)})
              (f:(A->bool)->bool)) [106]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),6,86,85,84,101,100,99,98,97,105;
              (CARD:((A->bool)->bool)->num)
              {(s:A->bool) INTER (X:A->bool) DELETE (a:A) | 
              (s:A->bool) IN
              (f:(A->bool)->bool)} <=
              (CARD:((A->bool)->bool)->num)
              ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
               (\(s:A->bool). (s:A->bool) DIFF {(a:A)})
              (f:(A->bool)->bool)) [107]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_IMP_LE),6,86,85,84,101,100,99,98,97,106;
              ((((/\) :bool->bool->bool)
                ((((<=) :num->num->bool) (n :num))
                 ((CARD :((A->bool)->bool)->num)
                  ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                   (\(v :A->bool).
                    (((?) :((A->bool)->bool)->bool)
                     (\(s :A->bool).
                      ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                         (v :A->bool))
                        ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                          (s :A->bool)) (f :(A->bool)->bool)))
                       ((((INTER) :(A->bool)->(A->bool)->A->bool)
                         (s :A->bool))
                        ((((DELETE) :(A->bool)->A->A->bool)
                          (X :A->bool)) (a :A)))))))))))
               ((((<=) :num->num->bool)
                 ((CARD :((A->bool)->bool)->num)
                  ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                   (\(v :A->bool).
                    (((?) :((A->bool)->bool)->bool)
                     (\(s :A->bool).
                      ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                         (v :A->bool))
                        ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                          (s :A->bool)) (f :(A->bool)->bool)))
                       ((((INTER) :(A->bool)->(A->bool)->A->bool)
                         (s :A->bool))
                        ((((DELETE) :(A->bool)->A->A->bool)
                          (X :A->bool)) (a :A))))))))))
                ((CARD :((A->bool)->bool)->num)
                 (((IMAGE :((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
                   (\(s :A->bool).
                    ((((DIFF) :(A->bool)->(A->bool)->A->bool)
                      (s :A->bool))
                     ((((INSERT) :A->(A->bool)->A->bool) (a :A))
                      (EMPTY :A->bool))))) (f :(A->bool)->bool))))) [108]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,86,85,84,101,100,99,98,97,107;
              (n:num) <=
              (CARD:((A->bool)->bool)->num)
              ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
               (\(s:A->bool). (s:A->bool) DIFF {(a:A)})
              (f:(A->bool)->bool)) [109]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (TRANS_TAC LE_TRANS (parse_term "CARD {s INTER X DELETE (a:A) | s IN f}")),6,86,85,84,101,100,99,98,97,108;
              (CARD:((A->bool)->bool)->num)
              ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
               (\(s:A->bool). (s:A->bool) DIFF {(a:A)})
              (f:(A->bool)->bool)) <=
              (n:num) /\
              (n:num) <=
              (CARD:((A->bool)->bool)->num)
              ((IMAGE:((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
               (\(s:A->bool). (s:A->bool) DIFF {(a:A)})
              (f:(A->bool)->bool)) [110]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,86,85,84,101,100,99,98,97,102,109;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [HAS_SIZE; SIMPLE_IMAGE; FINITE_IMAGE; GSYM LE_ANTISYM]),6,86,85,84,101,100,99,98,97,110;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "d = X DELETE (a:A)") SUBST_ALL_TAC),6,86,85,84,83,82,81,91,90,95,96;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,86,85,84,83,82,81,89;
        (?(a:A). (a:A) IN (X:A->bool) /\ ~((a:A) IN (d:A->bool)))
        ==> (?(x:A).
                 (x:A) IN (X:A->bool) /\
                 {(s:A->bool) DIFF {(x:A)} | (s:A->bool) IN
                                             (f:(A->bool)->bool)} HAS_SIZE
                 (n:num)) [111]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),6,86,85,84,83,82,81,88;
        (d:A->bool) PSUBSET (X:A->bool)
        ==> (?(x:A).
                 (x:A) IN (X:A->bool) /\
                 {(s:A->bool) DIFF {(x:A)} | (s:A->bool) IN
                                             (f:(A->bool)->bool)} HAS_SIZE
                 (n:num)) [112]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [PSUBSET_ALT]),6,86,85,84,83,82,81,111;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "(d:A->bool) PSUBSET X") MP_TAC),6,86,85,84,83,82,81,87,112;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [HAS_SIZE])),6,5,4,3,79,78,77,80;
    (?(d:A->bool).
         (d:A->bool) HAS_SIZE (n:num) - 1 /\
         (d:A->bool) SUBSET (X:A->bool) /\
         (n:num) <=
         (CARD:((A->bool)->bool)->num)
         {(s:A->bool) INTER (d:A->bool) | (s:A->bool) IN
                                          (f:(A->bool)->bool)})
    ==> (?(x:A).
             (x:A) IN (X:A->bool) /\
             {(s:A->bool) DIFF {(x:A)} | (s:A->bool) IN
                                         (f:(A->bool)->bool)} HAS_SIZE
             (n:num)) [113]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "d:A->bool") STRIP_ASSUME_TAC)),6,5,4,3,76;
    ((n:num) - 1 <= (n:num) - 1
     ==> (?(d:A->bool).
              (d:A->bool) HAS_SIZE (n:num) - 1 /\
              (d:A->bool) SUBSET (X:A->bool) /\
              (n:num) - 1 + 1 <=
              (CARD:((A->bool)->bool)->num)
              {(s:A->bool) INTER (d:A->bool) | (s:A->bool) IN
                                               (f:(A->bool)->bool)}))
    ==> (?(x:A).
             (x:A) IN (X:A->bool) /\
             {(s:A->bool) DIFF {(x:A)} | (s:A->bool) IN
                                         (f:(A->bool)->bool)} HAS_SIZE
             (n:num)) [114]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [LE_REFL; SUB_ADD]),6,5,4,3,113;
    ((n:num) - 1 <= (n:num) - 1
     ==> (?(d:A->bool).
              (d:A->bool) HAS_SIZE (n:num) - 1 /\
              (d:A->bool) SUBSET (X:A->bool) /\
              (CARD:((A->bool)->bool)->num)
              {(s:A->bool) INTER (d:A->bool) | (s:A->bool) IN
                                               (f:(A->bool)->bool)} >=
              (n:num) - 1 + 1))
    ==> (?(x:A).
             (x:A) IN (X:A->bool) /\
             {(s:A->bool) DIFF {(x:A)} | (s:A->bool) IN
                                         (f:(A->bool)->bool)} HAS_SIZE
             (n:num)) [115]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [GE]),6,5,4,3,114;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!m. m <= n - 1\n        ==> ?d:A->bool. d HAS_SIZE m /\\ d SUBSET X /\\\n                        CARD {s INTER d | s IN f} >= m + 1")
  ((o) MP_TAC (SPEC (parse_term "n - 1")))),6,5,4,3,75,115;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

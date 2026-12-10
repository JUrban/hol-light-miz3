(* ========================================================================= *)
(* #73: Erdos-Szekeres theorem on ascending / descending subsequences.       *)
(* ========================================================================= *)

let lemma = Miz3_inline.prove
 (`!f s. s = UNIONS (IMAGE (\a. {x | x IN s /\ f(x) = a}) (IMAGE f s))`,
  ("@binding:100/subsequence.ml:5:4:lemma:0", {miz|!(f:?142972->?142976) (s:?142972->bool).
    (s:?142972->bool) =
    (UNIONS:((?142972->bool)->bool)->?142972->bool)
    ((IMAGE:(?142976->?142972->bool)->(?142976->bool)->(?142972->bool)->bool)
     (\(a:?142976).
          {(x:?142972) | (x:?142972) IN (s:?142972->bool) /\
                         (f:?142972->?142976) (x:?142972) = (a:?142976)})
    ((IMAGE:(?142972->?142976)->(?142972->bool)->?142976->bool)
     (f:?142972->?142976)
    (s:?142972->bool))) [1]
proof
  let f be ?142972->?142976;
  let s be ?142972->bool;
  !(x:?142972).
      ((x:?142972) IN (s:?142972->bool)) =
      ((x:?142972) IN
       (UNIONS:((?142972->bool)->bool)->?142972->bool)
       ((IMAGE:(?142976->?142972->bool)->(?142976->bool)->(?142972->bool)->bool)
        (\(a:?142976).
             {(x':?142972) | (x':?142972) IN (s:?142972->bool) /\
                             (f:?142972->?142976) (x':?142972) =
                             (a:?142976)})
       ((IMAGE:(?142972->?142976)->(?142972->bool)->?142976->bool)
        (f:?142972->?142976)
       (s:?142972->bool)))) [2]
  proof
    let x be ?142972;
    ((x:?142972) IN (s:?142972->bool)) =
    (?(x':?142976).
    (?(x'':?142972).
    (x':?142976) = (f:?142972->?142976) (x'':?142972) /\
    (x'':?142972) IN (s:?142972->bool)) /\
    (x:?142972) IN (s:?142972->bool) /\
    (f:?142972->?142976) (x:?142972) = (x':?142976)) [3] by SET_TAC [];
    ((x:?142972) IN (s:?142972->bool)) =
    (?(x':?142976) (t:?142972->bool).
         ((t:?142972->bool) =
          {(x'':?142972) | (x'':?142972) IN (s:?142972->bool) /\
                           (f:?142972->?142976) (x'':?142972) =
                           (x':?142976)} /\
          (?(x'':?142972).
               (x':?142976) = (f:?142972->?142976) (x'':?142972) /\
               (x'':?142972) IN (s:?142972->bool))) /\
         (x:?142972) IN (t:?142972->bool)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [UNWIND_THM2; GSYM CONJ_ASSOC; IN_ELIM_THM]),3;
    ((x:?142972) IN (s:?142972->bool)) =
    (?(t:?142972->bool) (x':?142976).
         ((t:?142972->bool) =
          {(x'':?142972) | (x'':?142972) IN (s:?142972->bool) /\
                           (f:?142972->?142976) (x'':?142972) =
                           (x':?142976)} /\
          (?(x'':?142972).
               (x':?142976) = (f:?142972->?142976) (x'':?142972) /\
               (x'':?142972) IN (s:?142972->bool))) /\
         (x:?142972) IN (t:?142972->bool)) [5]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC RAND_CONV [SWAP_EXISTS_THM]),4;
    ((x:?142972) IN (s:?142972->bool)) =
    (?(t:?142972->bool).
         (?(x':?142976).
              (t:?142972->bool) =
              {(x'':?142972) | (x'':?142972) IN (s:?142972->bool) /\
                               (f:?142972->?142976) (x'':?142972) =
                               (x':?142976)} /\
              (?(x'':?142972).
                   (x':?142976) = (f:?142972->?142976) (x'':?142972) /\
                   (x'':?142972) IN (s:?142972->bool))) /\
         (x:?142972) IN (t:?142972->bool)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_AND_EXISTS_THM]),5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_UNIONS; IN_ELIM_THM; IN_IMAGE]),6;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [EXTENSION]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Pigeonhole lemma.                                                         *)
(* ------------------------------------------------------------------------- *)

let PIGEONHOLE_LEMMA = Miz3_inline.prove
 (`!f:A->B s n.
        FINITE s /\ (n - 1) * CARD(IMAGE f s) < CARD s
        ==> ?t a. t SUBSET s /\ t HAS_SIZE n /\ (!x. x IN t ==> f(x) = a)`,
  ("@binding:100/subsequence.ml:17:4:PIGEONHOLE_LEMMA:0", {miz|!(f:A->B) (s:A->bool) (n:num).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    ((n:num) - 1) *
    (CARD:(B->bool)->num)
    ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool)) <
    (CARD:(A->bool)->num) (s:A->bool)
    ==> (?(t:A->bool) (a:B).
             (t:A->bool) SUBSET (s:A->bool) /\
             (t:A->bool) HAS_SIZE (n:num) /\
             (!(x:A). (x:A) IN (t:A->bool) ==> (f:A->B) (x:A) = (a:B))) [1]
proof
  !(s:A->bool) (n:num) (f:A->B).
      (FINITE:(A->bool)->bool) (s:A->bool) /\
      ((n:num) - 1) *
      (CARD:(B->bool)->num)
      ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool)) <
      (CARD:(A->bool)->num) (s:A->bool)
      ==> (?(t:A->bool) (a:B).
               (t:A->bool) SUBSET (s:A->bool) /\
               (t:A->bool) HAS_SIZE (n:num) /\
               (!(x:A).
                    (x:A) IN (t:A->bool) ==> (f:A->B) (x:A) = (a:B))) [2]
  proof
    let s be A->bool;
    let n be num;
    let f be A->B;
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> ((n:num) - 1) *
        (CARD:(B->bool)->num)
        ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool)) <
        (CARD:(A->bool)->num) (s:A->bool)
    ==> (?(t:A->bool) (a:B).
             (t:A->bool) SUBSET (s:A->bool) /\
             (t:A->bool) HAS_SIZE (n:num) /\
             (!(x:A). (x:A) IN (t:A->bool) ==> (f:A->B) (x:A) = (a:B))) [3]
    proof
      assume (FINITE:(A->bool)->bool) (s:A->bool) [4];
      ~(?(t:A->bool) (a:B).
            (t:A->bool) SUBSET (s:A->bool) /\
            (t:A->bool) HAS_SIZE (n:num) /\
            (!(x:A). (x:A) IN (t:A->bool) ==> (f:A->B) (x:A) = (a:B)))
      ==> (CARD:(A->bool)->num)
          ((UNIONS:((A->bool)->bool)->A->bool)
          ((IMAGE:(B->A->bool)->(B->bool)->(A->bool)->bool)
           (\(a:B).
                {(x:A) | (x:A) IN (s:A->bool) /\ (f:A->B) (x:A) = (a:B)})
          ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool)))) <=
          ((n:num) - 1) *
          (CARD:(B->bool)->num)
          ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool)) [5]
      proof
        assume ~(?(t:A->bool) (a:B).
                     (t:A->bool) SUBSET (s:A->bool) /\
                     (t:A->bool) HAS_SIZE (n:num) /\
                     (!(x:A).
                          (x:A) IN (t:A->bool)
                          ==> (f:A->B) (x:A) = (a:B))) [6];
        (((!) :(A->bool)->bool)
         (\(x :A).
          ((((==>) :bool->bool->bool)
            ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
           ((((/\) :bool->bool->bool)
             ((FINITE :(A->bool)->bool)
              ((GSPEC :(A->bool)->A->bool)
               (\(v :A).
                (((?) :(A->bool)->bool)
                 (\(x' :A).
                  ((((SETSPEC :A->bool->A->bool) (v :A))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :A->(A->bool)->bool) (x' :A))
                       (s :A->bool)))
                     ((((=) :B->B->bool) ((f :A->B) (x' :A)))
                      ((f :A->B) (x :A))))) (x' :A))))))))
            ((((<=) :num->num->bool)
              ((CARD :(A->bool)->num)
               ((GSPEC :(A->bool)->A->bool)
                (\(v :A).
                 (((?) :(A->bool)->bool)
                  (\(x' :A).
                   ((((SETSPEC :A->bool->A->bool) (v :A))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :A->(A->bool)->bool) (x' :A))
                        (s :A->bool)))
                      ((((=) :B->B->bool) ((f :A->B) (x' :A)))
                       ((f :A->B) (x :A))))) (x' :A))))))))
             ((((-) :num->num->num) (n :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))) [7]
        proof
          let x be A;
          ((((==>) :bool->bool->bool)
            ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
           ((((/\) :bool->bool->bool)
             ((FINITE :(A->bool)->bool)
              ((GSPEC :(A->bool)->A->bool)
               (\(v :A).
                (((?) :(A->bool)->bool)
                 (\(x' :A).
                  ((((SETSPEC :A->bool->A->bool) (v :A))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :A->(A->bool)->bool) (x' :A))
                       (s :A->bool)))
                     ((((=) :B->B->bool) ((f :A->B) (x' :A)))
                      ((f :A->B) (x :A))))) (x' :A))))))))
            ((((<=) :num->num->bool)
              ((CARD :(A->bool)->num)
               ((GSPEC :(A->bool)->A->bool)
                (\(v :A).
                 (((?) :(A->bool)->bool)
                  (\(x' :A).
                   ((((SETSPEC :A->bool->A->bool) (v :A))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :A->(A->bool)->bool) (x' :A))
                        (s :A->bool)))
                      ((((=) :B->B->bool) ((f :A->B) (x' :A)))
                       ((f :A->B) (x :A))))) (x' :A))))))))
             ((((-) :num->num->num) (n :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [8]
          proof
            assume (x:A) IN (s:A->bool) [9];
            (FINITE:(A->bool)->bool) (s:A->bool) /\
            {(x':A) | (x':A) IN (s:A->bool) /\
                      (f:A->B) (x':A) = (f:A->B) (x:A)} SUBSET
            (s:A->bool) [10]
              by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [SUBSET; IN_ELIM_THM]),4,6,9;
            ?(t:A->bool).
                (FINITE:(A->bool)->bool) (t:A->bool) /\
                {(x':A) | (x':A) IN (s:A->bool) /\
                          (f:A->B) (x':A) = (f:A->B) (x:A)} SUBSET
                (t:A->bool) [11]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "s:A->bool")),4,6,9,10;
            (FINITE:(A->bool)->bool)
            {(x':A) | (x':A) IN (s:A->bool) /\
                      (f:A->B) (x':A) = (f:A->B) (x:A)} [12]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),4,6,9,11;
            ((((==>) :bool->bool->bool)
              ((FINITE :(A->bool)->bool)
               ((GSPEC :(A->bool)->A->bool)
                (\(v :A).
                 (((?) :(A->bool)->bool)
                  (\(x' :A).
                   ((((SETSPEC :A->bool->A->bool) (v :A))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :A->(A->bool)->bool) (x' :A))
                        (s :A->bool)))
                      ((((=) :B->B->bool) ((f :A->B) (x' :A)))
                       ((f :A->B) (x :A))))) (x' :A))))))))
             ((((<=) :num->num->bool)
               ((CARD :(A->bool)->num)
                ((GSPEC :(A->bool)->A->bool)
                 (\(v :A).
                  (((?) :(A->bool)->bool)
                   (\(x' :A).
                    ((((SETSPEC :A->bool->A->bool) (v :A))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :A->(A->bool)->bool) (x' :A))
                         (s :A->bool)))
                       ((((=) :B->B->bool) ((f :A->B) (x' :A)))
                        ((f :A->B) (x :A))))) (x' :A))))))))
              ((((-) :num->num->num) (n :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))) [13]
            proof
              assume (FINITE:(A->bool)->bool)
                     {(x':A) | (x':A) IN (s:A->bool) /\
                      (f:A->B) (x':A) = (f:A->B) (x:A)} [14];
              (n:num) <=
              (CARD:(A->bool)->num)
              {(x':A) | (x':A) IN (s:A->bool) /\
                        (f:A->B) (x':A) = (f:A->B) (x:A)}
              ==> (F:bool) [15]
              proof
                assume (n:num) <=
                       (CARD:(A->bool)->num)
                       {(x':A) | (x':A) IN (s:A->bool) /\
                                 (f:A->B) (x':A) = (f:A->B) (x:A)} [16];
                !(t:A->bool).
                    (t:A->bool) SUBSET
                    {(y:A) | (y:A) IN (s:A->bool) /\
                             (f:A->B) (y:A) = (f:A->B) (x:A)} /\
                    (t:A->bool) HAS_SIZE (n:num)
                    ==> (?(a:B).
                             (t:A->bool) SUBSET (s:A->bool) /\
                             (t:A->bool) HAS_SIZE (n:num) /\
                             (!(x':A).
                                  (x':A) IN (t:A->bool)
                                  ==> (f:A->B) (x':A) = (a:B))) [17]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (SET_TAC []),4,9,14,16;
                (?(t:A->bool).
                     (t:A->bool) SUBSET
                     {(y:A) | (y:A) IN (s:A->bool) /\
                              (f:A->B) (y:A) = (f:A->B) (x:A)} /\
                     (t:A->bool) HAS_SIZE (n:num))
                ==> (?(t:A->bool) (a:B).
                         (t:A->bool) SUBSET (s:A->bool) /\
                         (t:A->bool) HAS_SIZE (n:num) /\
                         (!(x':A).
                              (x':A) IN (t:A->bool)
                              ==> (f:A->B) (x':A) = (a:B))) [18]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),4,9,14,16,17;
                ((((==>) :bool->bool->bool)
                  ((((==>) :bool->bool->bool)
                    ((((<=) :num->num->bool) (n :num))
                     ((CARD :(A->bool)->num)
                      ((GSPEC :(A->bool)->A->bool)
                       (\(v :A).
                        (((?) :(A->bool)->bool)
                         (\(y :A).
                          ((((SETSPEC :A->bool->A->bool) (v :A))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :A->(A->bool)->bool) (y :A))
                               (s :A->bool)))
                             ((((=) :B->B->bool) ((f :A->B) (y :A)))
                              ((f :A->B) (x :A))))) (y :A)))))))))
                   (((?) :((A->bool)->bool)->bool)
                    (\(t :A->bool).
                     ((((/\) :bool->bool->bool)
                       ((((SUBSET) :(A->bool)->(A->bool)->bool)
                         (t :A->bool))
                        ((GSPEC :(A->bool)->A->bool)
                         (\(v :A).
                          (((?) :(A->bool)->bool)
                           (\(y :A).
                            ((((SETSPEC :A->bool->A->bool) (v :A))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :A->(A->bool)->bool) (y :A))
                                 (s :A->bool)))
                               ((((=) :B->B->bool) ((f :A->B) (y :A)))
                                ((f :A->B) (x :A))))) (y :A))))))))
                      ((((HAS_SIZE) :(A->bool)->num->bool)
                        (t :A->bool)) (n :num)))))))
                 (((?) :((A->bool)->bool)->bool)
                  (\(t :A->bool).
                   (((?) :(B->bool)->bool)
                    (\(a :B).
                     ((((/\) :bool->bool->bool)
                       ((((SUBSET) :(A->bool)->(A->bool)->bool)
                         (t :A->bool)) (s :A->bool)))
                      ((((/\) :bool->bool->bool)
                        ((((HAS_SIZE) :(A->bool)->num->bool)
                          (t :A->bool)) (n :num)))
                       (((!) :(A->bool)->bool)
                        (\(x' :A).
                         ((((==>) :bool->bool->bool)
                           ((((IN) :A->(A->bool)->bool) (x' :A))
                            (t :A->bool)))
                          ((((=) :B->B->bool) ((f :A->B) (x' :A)))
                           (a :B)))))))))))) [19]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,9,14,16,18;
                ((((==>) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(n' :num).
                    ((((==>) :bool->bool->bool)
                      ((((<=) :num->num->bool) (n' :num))
                       ((CARD :(A->bool)->num)
                        ((GSPEC :(A->bool)->A->bool)
                         (\(v :A).
                          (((?) :(A->bool)->bool)
                           (\(y :A).
                            ((((SETSPEC :A->bool->A->bool) (v :A))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :A->(A->bool)->bool) (y :A))
                                 (s :A->bool)))
                               ((((=) :B->B->bool) ((f :A->B) (y :A)))
                                ((f :A->B) (x :A))))) (y :A)))))))))
                     (((?) :((A->bool)->bool)->bool)
                      (\(t :A->bool).
                       ((((/\) :bool->bool->bool)
                         ((((SUBSET) :(A->bool)->(A->bool)->bool)
                           (t :A->bool))
                          ((GSPEC :(A->bool)->A->bool)
                           (\(v :A).
                            (((?) :(A->bool)->bool)
                             (\(y :A).
                              ((((SETSPEC :A->bool->A->bool) (v :A))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :A->(A->bool)->bool) (y :A))
                                   (s :A->bool)))
                                 ((((=) :B->B->bool)
                                   ((f :A->B) (y :A)))
                                  ((f :A->B) (x :A))))) (y :A))))))))
                        ((((HAS_SIZE) :(A->bool)->num->bool)
                          (t :A->bool)) (n' :num)))))))))
                 (((?) :((A->bool)->bool)->bool)
                  (\(t :A->bool).
                   (((?) :(B->bool)->bool)
                    (\(a :B).
                     ((((/\) :bool->bool->bool)
                       ((((SUBSET) :(A->bool)->(A->bool)->bool)
                         (t :A->bool)) (s :A->bool)))
                      ((((/\) :bool->bool->bool)
                        ((((HAS_SIZE) :(A->bool)->num->bool)
                          (t :A->bool)) (n :num)))
                       (((!) :(A->bool)->bool)
                        (\(x' :A).
                         ((((==>) :bool->bool->bool)
                           ((((IN) :A->(A->bool)->bool) (x' :A))
                            (t :A->bool)))
                          ((((=) :B->B->bool) ((f :A->B) (x' :A)))
                           (a :B)))))))))))) [20]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "n:num")))),4,9,14,16,19;
                ((((==>) :bool->bool->bool)
                  ((((==>) :bool->bool->bool)
                    ((FINITE :(A->bool)->bool)
                     ((GSPEC :(A->bool)->A->bool)
                      (\(v :A).
                       (((?) :(A->bool)->bool)
                        (\(y :A).
                         ((((SETSPEC :A->bool->A->bool) (v :A))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :A->(A->bool)->bool) (y :A))
                              (s :A->bool)))
                            ((((=) :B->B->bool) ((f :A->B) (y :A)))
                             ((f :A->B) (x :A))))) (y :A))))))))
                   (((!) :(num->bool)->bool)
                    (\(n' :num).
                     ((((==>) :bool->bool->bool)
                       ((((<=) :num->num->bool) (n' :num))
                        ((CARD :(A->bool)->num)
                         ((GSPEC :(A->bool)->A->bool)
                          (\(v :A).
                           (((?) :(A->bool)->bool)
                            (\(y :A).
                             ((((SETSPEC :A->bool->A->bool) (v :A))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :A->(A->bool)->bool) (y :A))
                                  (s :A->bool)))
                                ((((=) :B->B->bool) ((f :A->B) (y :A)))
                                 ((f :A->B) (x :A))))) (y :A)))))))))
                      (((?) :((A->bool)->bool)->bool)
                       (\(t :A->bool).
                        ((((/\) :bool->bool->bool)
                          ((((SUBSET) :(A->bool)->(A->bool)->bool)
                            (t :A->bool))
                           ((GSPEC :(A->bool)->A->bool)
                            (\(v :A).
                             (((?) :(A->bool)->bool)
                              (\(y :A).
                               ((((SETSPEC :A->bool->A->bool) (v :A))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :A->(A->bool)->bool) (y :A))
                                    (s :A->bool)))
                                  ((((=) :B->B->bool)
                                    ((f :A->B) (y :A)))
                                   ((f :A->B) (x :A))))) (y :A))))))))
                         ((((HAS_SIZE) :(A->bool)->num->bool)
                           (t :A->bool)) (n' :num))))))))))
                 (((?) :((A->bool)->bool)->bool)
                  (\(t :A->bool).
                   (((?) :(B->bool)->bool)
                    (\(a :B).
                     ((((/\) :bool->bool->bool)
                       ((((SUBSET) :(A->bool)->(A->bool)->bool)
                         (t :A->bool)) (s :A->bool)))
                      ((((/\) :bool->bool->bool)
                        ((((HAS_SIZE) :(A->bool)->num->bool)
                          (t :A->bool)) (n :num)))
                       (((!) :(A->bool)->bool)
                        (\(x' :A).
                         ((((==>) :bool->bool->bool)
                           ((((IN) :A->(A->bool)->bool) (x' :A))
                            (t :A->bool)))
                          ((((=) :B->B->bool) ((f :A->B) (x' :A)))
                           (a :B)))))))))))) [21]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,9,14,16,20;
                ?(t:A->bool) (a:B).
                    (t:A->bool) SUBSET (s:A->bool) /\
                    (t:A->bool) HAS_SIZE (n:num) /\
                    (!(x:A).
                         (x:A) IN (t:A->bool)
                         ==> (f:A->B) (x:A) = (a:B)) [22]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "{y | y IN s /\\ (f:A->B) y = f x}") CHOOSE_SUBSET)),4,9,14,16,21;
                ~(?(t:A->bool) (a:B).
                      (t:A->bool) SUBSET (s:A->bool) /\
                      (t:A->bool) HAS_SIZE (n:num) /\
                      (!(x:A).
                           (x:A) IN (t:A->bool)
                           ==> (f:A->B) (x:A) = (a:B)))
                ==> (F:bool) [23]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC []),4,9,14,16,22;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (check ((o) is_neg concl)))),4,6,9,14,16,23;
              ~((n:num) <=
                (CARD:(A->bool)->num)
                {(x':A) | (x':A) IN (s:A->bool) /\
                          (f:A->B) (x':A) = (f:A->B) (x:A)}) [24]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),4,6,9,14,15;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "~(n <= x) ==> x <= n - 1"))),4,6,9,14,24;
            ((((/\) :bool->bool->bool)
              ((FINITE :(A->bool)->bool)
               ((GSPEC :(A->bool)->A->bool)
                (\(v :A).
                 (((?) :(A->bool)->bool)
                  (\(x' :A).
                   ((((SETSPEC :A->bool->A->bool) (v :A))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :A->(A->bool)->bool) (x' :A))
                        (s :A->bool)))
                      ((((=) :B->B->bool) ((f :A->B) (x' :A)))
                       ((f :A->B) (x :A))))) (x' :A))))))))
             ((((==>) :bool->bool->bool)
               ((FINITE :(A->bool)->bool)
                ((GSPEC :(A->bool)->A->bool)
                 (\(v :A).
                  (((?) :(A->bool)->bool)
                   (\(x' :A).
                    ((((SETSPEC :A->bool->A->bool) (v :A))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :A->(A->bool)->bool) (x' :A))
                         (s :A->bool)))
                       ((((=) :B->B->bool) ((f :A->B) (x' :A)))
                        ((f :A->B) (x :A))))) (x' :A))))))))
              ((((<=) :num->num->bool)
                ((CARD :(A->bool)->num)
                 ((GSPEC :(A->bool)->A->bool)
                  (\(v :A).
                   (((?) :(A->bool)->bool)
                    (\(x' :A).
                     ((((SETSPEC :A->bool->A->bool) (v :A))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :A->(A->bool)->bool) (x' :A))
                          (s :A->bool)))
                        ((((=) :B->B->bool) ((f :A->B) (x' :A)))
                         ((f :A->B) (x :A))))) (x' :A))))))))
               ((((-) :num->num->num) (n :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))) [25]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),4,6,9,12,13;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a /\\ (a ==> b) ==> a /\\ b"))),4,6,9,25;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),4,6,8;
        (((!) :(B->bool)->bool)
         (\(x :B).
          ((((==>) :bool->bool->bool)
            ((((IN) :B->(B->bool)->bool) (x :B))
             (((IMAGE :(A->B)->(A->bool)->B->bool) (f :A->B))
              (s :A->bool))))
           ((((/\) :bool->bool->bool)
             ((FINITE :(A->bool)->bool)
              ((GSPEC :(A->bool)->A->bool)
               (\(v :A).
                (((?) :(A->bool)->bool)
                 (\(x' :A).
                  ((((SETSPEC :A->bool->A->bool) (v :A))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :A->(A->bool)->bool) (x' :A))
                       (s :A->bool)))
                     ((((=) :B->B->bool) ((f :A->B) (x' :A))) (x :B))))
                   (x' :A))))))))
            ((((<=) :num->num->bool)
              ((CARD :(A->bool)->num)
               ((GSPEC :(A->bool)->A->bool)
                (\(v :A).
                 (((?) :(A->bool)->bool)
                  (\(x' :A).
                   ((((SETSPEC :A->bool->A->bool) (v :A))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :A->(A->bool)->bool) (x' :A))
                        (s :A->bool)))
                      ((((=) :B->B->bool) ((f :A->B) (x' :A))) (x :B))))
                    (x' :A))))))))
             ((((-) :num->num->num) (n :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))) [26]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FORALL_IN_IMAGE]),4,6,7;
        ((((/\) :bool->bool->bool)
          ((((HAS_SIZE) :(B->bool)->num->bool)
            (((IMAGE :(A->B)->(A->bool)->B->bool) (f :A->B))
             (s :A->bool)))
           ((CARD :(B->bool)->num)
            (((IMAGE :(A->B)->(A->bool)->B->bool) (f :A->B))
             (s :A->bool)))))
         (((!) :(B->bool)->bool)
          (\(x :B).
           ((((==>) :bool->bool->bool)
             ((((IN) :B->(B->bool)->bool) (x :B))
              (((IMAGE :(A->B)->(A->bool)->B->bool) (f :A->B))
               (s :A->bool))))
            ((((/\) :bool->bool->bool)
              ((FINITE :(A->bool)->bool)
               ((\(a :B).
                 ((GSPEC :(A->bool)->A->bool)
                  (\(v :A).
                   (((?) :(A->bool)->bool)
                    (\(x' :A).
                     ((((SETSPEC :A->bool->A->bool) (v :A))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :A->(A->bool)->bool) (x' :A))
                          (s :A->bool)))
                        ((((=) :B->B->bool) ((f :A->B) (x' :A)))
                         (a :B)))) (x' :A))))))) (x :B))))
             ((((<=) :num->num->bool)
               ((CARD :(A->bool)->num)
                ((\(a :B).
                  ((GSPEC :(A->bool)->A->bool)
                   (\(v :A).
                    (((?) :(A->bool)->bool)
                     (\(x' :A).
                      ((((SETSPEC :A->bool->A->bool) (v :A))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :A->(A->bool)->bool) (x' :A))
                           (s :A->bool)))
                         ((((=) :B->B->bool) ((f :A->B) (x' :A)))
                          (a :B)))) (x' :A))))))) (x :B))))
              ((((-) :num->num->num) (n :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))) [27]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [HAS_SIZE; FINITE_IMAGE]),4,6,26;
        (CARD:(A->bool)->num)
        ((UNIONS:((A->bool)->bool)->A->bool)
        ((IMAGE:(B->A->bool)->(B->bool)->(A->bool)->bool)
         (\(a:B).
              {(x:A) | (x:A) IN (s:A->bool) /\ (f:A->B) (x:A) = (a:B)})
        ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool)))) <=
        (CARD:(B->bool)->num)
        ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool)) *
        ((n:num) - 1) [28] by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (REWRITE_RULE [SET_RULE (parse_term "{t x | x IN s} = IMAGE t s")]
     CARD_UNIONS_LE)),4,6,27;
      qed
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC RAND_CONV [MULT_SYM]),4,6,28;
      ~(?(t:A->bool) (a:B).
            (t:A->bool) SUBSET (s:A->bool) /\
            (t:A->bool) HAS_SIZE (n:num) /\
            (!(x:A). (x:A) IN (t:A->bool) ==> (f:A->B) (x:A) = (a:B)))
      ==> ~(((n:num) - 1) *
            (CARD:(B->bool)->num)
            ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool)) <
            (CARD:(A->bool)->num)
            ((UNIONS:((A->bool)->bool)->A->bool)
            ((IMAGE:(B->A->bool)->(B->bool)->(A->bool)->bool)
             (\(a:B).
                  {(x:A) | (x:A) IN (s:A->bool) /\
                           (f:A->B) (x:A) = (a:B)})
            ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool))))) [29]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NOT_LT]),4,5;
      ((n:num) - 1) *
      (CARD:(B->bool)->num)
      ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool)) <
      (CARD:(A->bool)->num)
      ((UNIONS:((A->bool)->bool)->A->bool)
      ((IMAGE:(B->A->bool)->(B->bool)->(A->bool)->bool)
       (\(a:B).
            {(x:A) | (x:A) IN (s:A->bool) /\ (f:A->B) (x:A) = (a:B)})
      ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool))))
      ==> (?(t:A->bool) (a:B).
               (t:A->bool) SUBSET (s:A->bool) /\
               (t:A->bool) HAS_SIZE (n:num) /\
               (!(x:A).
                    (x:A) IN (t:A->bool) ==> (f:A->B) (x:A) = (a:B))) [30]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM]),4,29;
      (s:A->bool) =
      (UNIONS:((A->bool)->bool)->A->bool)
      ((IMAGE:(B->A->bool)->(B->bool)->(A->bool)->bool)
       (\(a:B).
            {(x:A) | (x:A) IN (s:A->bool) /\ (f:A->B) (x:A) = (a:B)})
      ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool)))
      ==> ((n:num) - 1) *
          (CARD:(B->bool)->num)
          ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool)) <
          (CARD:(A->bool)->num) (s:A->bool)
      ==> (?(t:A->bool) (a:B).
               (t:A->bool) SUBSET (s:A->bool) /\
               (t:A->bool) HAS_SIZE (n:num) /\
               (!(x:A).
                    (x:A) IN (t:A->bool) ==> (f:A->B) (x:A) = (a:B))) [31]
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (fun th -> GEN_REWRITE_TAC ((o) LAND_CONV (funpow 2 RAND_CONV)) [th])),4,30;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC (ISPECL [parse_term "f:A->B"; parse_term "s:A->bool"] lemma)),4,31;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Abbreviation for "monotonicity of f on s w.r.t. ordering r".              *)
(* ------------------------------------------------------------------------- *)

let mono_on = define
 `mono_on (f:num->real) r s <=>
    !i j. i IN s /\ j IN s /\ i <= j ==> r (f i) (f j)`;;

let MONO_ON_SUBSET = Miz3_inline.prove
 (`!s t. t SUBSET s /\ mono_on f r s ==> mono_on f r t`,
  ("@binding:100/subsequence.ml:48:4:MONO_ON_SUBSET:0", {miz|parameter f be num->real;
parameter r be real->real->bool;
!(s:num->bool) (t:num->bool).
    (t:num->bool) SUBSET (s:num->bool) /\
    (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
    (f:num->real)
    (r:real->real->bool)
    (s:num->bool)
    ==> (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
        (f:num->real)
        (r:real->real->bool)
        (t:num->bool) [1]
proof
  !(s:num->bool) (t:num->bool).
      (!(x:num). (x:num) IN (t:num->bool) ==> (x:num) IN (s:num->bool)) /\
      (!(i:num) (j:num).
           (i:num) IN (s:num->bool) /\
           (j:num) IN (s:num->bool) /\
           (i:num) <= (j:num)
           ==> (r:real->real->bool) ((f:num->real) (i:num))
               ((f:num->real) (j:num)))
      ==> (!(i:num) (j:num).
               (i:num) IN (t:num->bool) /\
               (j:num) IN (t:num->bool) /\
               (i:num) <= (j:num)
               ==> (r:real->real->bool) ((f:num->real) (i:num))
                   ((f:num->real) (j:num))) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [mono_on; SUBSET]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The main result.                                                          *)
(* ------------------------------------------------------------------------- *)

let ERDOS_SZEKERES = Miz3_inline.prove
 (`!f:num->real m n.
        (?s. s SUBSET (1..m*n+1) /\ s HAS_SIZE (m + 1) /\ mono_on f (<=) s) \/
        (?s. s SUBSET (1..m*n+1) /\ s HAS_SIZE (n + 1) /\ mono_on f (>=) s)`,
  ("@binding:100/subsequence.ml:56:4:ERDOS_SZEKERES:0", {miz|!(f:num->real) (m:num) (n:num).
    (?(s:num->bool).
         (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
         (s:num->bool) HAS_SIZE (m:num) + 1 /\
         (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
         (f:num->real)
         (real_le:real->real->bool)
         (s:num->bool)) \/
    (?(s:num->bool).
         (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
         (s:num->bool) HAS_SIZE (n:num) + 1 /\
         (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
         (f:num->real)
         (real_ge:real->real->bool)
         (s:num->bool)) [1]
proof
  !(m:num) (n:num) (f:num->real).
      (?(s:num->bool).
           (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
           (s:num->bool) HAS_SIZE (m:num) + 1 /\
           (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
           (f:num->real)
           (real_le:real->real->bool)
           (s:num->bool)) \/
      (?(s:num->bool).
           (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
           (s:num->bool) HAS_SIZE (n:num) + 1 /\
           (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
           (f:num->real)
           (real_ge:real->real->bool)
           (s:num->bool)) [2]
  proof
    let m n be num;
    let f be num->real;
    !(i:num).
        (i:num) IN 1..(m:num) * (n:num) + 1
        ==> (?(k:num).
                 (?(s:num->bool).
                      (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                      (s:num->bool) HAS_SIZE (k:num) /\
                      (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                      (f:num->real)
                      (real_le:real->real->bool)
                      (s:num->bool) /\
                      (i:num) IN (s:num->bool) /\
                      (!(j:num).
                           (j:num) IN (s:num->bool)
                           ==> (i:num) <= (j:num))) /\
                 (!(l:num).
                      (?(s:num->bool).
                           (s:num->bool) SUBSET
                           1..(m:num) * (n:num) + 1 /\
                           (s:num->bool) HAS_SIZE (l:num) /\
                           (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                           (f:num->real)
                           (real_le:real->real->bool)
                           (s:num->bool) /\
                           (i:num) IN (s:num->bool) /\
                           (!(j:num).
                                (j:num) IN (s:num->bool)
                                ==> (i:num) <= (j:num)))
                      ==> (l:num) <= (k:num))) [3]
    proof
      let i be num;
      assume (i:num) IN 1..(m:num) * (n:num) + 1 [4];
      (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
      (f:num->real)
      (real_le:real->real->bool)
      {(i:num)} [5]
        by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [mono_on; IN_SING; REAL_LE_REFL]),4;
      ((FINITE:(num->bool)->bool) {} /\
       (CARD:(num->bool)->num) {(i:num)} = 1) /\
      (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
      (f:num->real)
      (real_le:real->real->bool)
      {(i:num)} [6]
        by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [FINITE_RULES; CARD_CLAUSES; NOT_IN_EMPTY; ARITH]),4,5;
      {(i:num)} SUBSET 1..(m:num) * (n:num) + 1 /\
      {(i:num)} HAS_SIZE 1 /\
      (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
      (f:num->real)
      (real_le:real->real->bool)
      {(i:num)} /\
      (i:num) IN {(i:num)} /\
      (!(j:num). (j:num) IN {(i:num)} ==> (i:num) <= (j:num)) [7]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [SUBSET; IN_SING; LE_REFL; HAS_SIZE; FINITE_INSERT]),4,6;
      ?(l:num) (s:num->bool).
          (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
          (s:num->bool) HAS_SIZE (l:num) /\
          (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
          (f:num->real)
          (real_le:real->real->bool)
          (s:num->bool) /\
          (i:num) IN (s:num->bool) /\
          (!(j:num). (j:num) IN (s:num->bool) ==> (i:num) <= (j:num)) [8]
        by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY EXISTS_TAC [parse_term "1"; parse_term "{i:num}"]),4,7;
      !(l:num).
          (?(s:num->bool).
               (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
               (s:num->bool) HAS_SIZE (l:num) /\
               (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
               (f:num->real)
               (real_le:real->real->bool)
               (s:num->bool) /\
               (i:num) IN (s:num->bool) /\
               (!(j:num).
                    (j:num) IN (s:num->bool) ==> (i:num) <= (j:num)))
          ==> (l:num) <=
              (CARD:(num->bool)->num) (1..(m:num) * (n:num) + 1) [9]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [CARD_SUBSET; FINITE_NUMSEG; HAS_SIZE]),4;
      ?(M:num).
          !(l:num).
              (?(s:num->bool).
                   (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                   (s:num->bool) HAS_SIZE (l:num) /\
                   (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                   (f:num->real)
                   (real_le:real->real->bool)
                   (s:num->bool) /\
                   (i:num) IN (s:num->bool) /\
                   (!(j:num).
                        (j:num) IN (s:num->bool) ==> (i:num) <= (j:num)))
              ==> (l:num) <= (M:num) [10]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "CARD(1..m*n+1)")),4,9;
      (?(l:num) (s:num->bool).
           (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
           (s:num->bool) HAS_SIZE (l:num) /\
           (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
           (f:num->real)
           (real_le:real->real->bool)
           (s:num->bool) /\
           (i:num) IN (s:num->bool) /\
           (!(j:num). (j:num) IN (s:num->bool) ==> (i:num) <= (j:num))) /\
      (?(M:num).
           !(l:num).
               (?(s:num->bool).
                    (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                    (s:num->bool) HAS_SIZE (l:num) /\
                    (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                    (f:num->real)
                    (real_le:real->real->bool)
                    (s:num->bool) /\
                    (i:num) IN (s:num->bool) /\
                    (!(j:num).
                         (j:num) IN (s:num->bool)
                         ==> (i:num) <= (j:num)))
               ==> (l:num) <= (M:num)) [11]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,8,10;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM num_MAX]),4,11;
    !(t:num->num).
        (!(i:num).
             (i:num) IN 1..(m:num) * (n:num) + 1
             ==> (?(s:num->bool).
                      (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                      (s:num->bool) HAS_SIZE (t:num->num) (i:num) /\
                      (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                      (f:num->real)
                      (real_le:real->real->bool)
                      (s:num->bool) /\
                      (i:num) IN (s:num->bool) /\
                      (!(j:num).
                           (j:num) IN (s:num->bool)
                           ==> (i:num) <= (j:num))) /\
                 (!(l:num).
                      (?(s:num->bool).
                           (s:num->bool) SUBSET
                           1..(m:num) * (n:num) + 1 /\
                           (s:num->bool) HAS_SIZE (l:num) /\
                           (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                           (f:num->real)
                           (real_le:real->real->bool)
                           (s:num->bool) /\
                           (i:num) IN (s:num->bool) /\
                           (!(j:num).
                                (j:num) IN (s:num->bool)
                                ==> (i:num) <= (j:num)))
                      ==> (l:num) <= (t:num->num) (i:num)))
        ==> (?(s:num->bool).
                 (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                 (s:num->bool) HAS_SIZE (m:num) + 1 /\
                 (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                 (f:num->real)
                 (real_le:real->real->bool)
                 (s:num->bool)) \/
            (?(s:num->bool).
                 (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                 (s:num->bool) HAS_SIZE (n:num) + 1 /\
                 (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                 (f:num->real)
                 (real_ge:real->real->bool)
                 (s:num->bool)) [12]
    proof
      let t be num->num;
      assume !(i:num).
                 (i:num) IN 1..(m:num) * (n:num) + 1
                 ==> (?(s:num->bool).
                          (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                          (s:num->bool) HAS_SIZE (t:num->num) (i:num) /\
                          (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                          (f:num->real)
                          (real_le:real->real->bool)
                          (s:num->bool) /\
                          (i:num) IN (s:num->bool) /\
                          (!(j:num).
                               (j:num) IN (s:num->bool)
                               ==> (i:num) <= (j:num))) /\
                     (!(l:num).
                          (?(s:num->bool).
                               (s:num->bool) SUBSET
                               1..(m:num) * (n:num) + 1 /\
                               (s:num->bool) HAS_SIZE (l:num) /\
                               (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                               (f:num->real)
                               (real_le:real->real->bool)
                               (s:num->bool) /\
                               (i:num) IN (s:num->bool) /\
                               (!(j:num).
                                    (j:num) IN (s:num->bool)
                                    ==> (i:num) <= (j:num)))
                          ==> (l:num) <= (t:num->num) (i:num)) [13];
      (?(i:num).
           (i:num) IN 1..(m:num) * (n:num) + 1 /\
           (m:num) + 1 <= (t:num->num) (i:num))
      ==> (?(s:num->bool).
               (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
               (s:num->bool) HAS_SIZE (m:num) + 1 /\
               (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
               (f:num->real)
               (real_le:real->real->bool)
               (s:num->bool)) \/
          (?(s:num->bool).
               (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
               (s:num->bool) HAS_SIZE (n:num) + 1 /\
               (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
               (f:num->real)
               (real_ge:real->real->bool)
               (s:num->bool)) [14]
      proof
        assume ?(i:num).
                   (i:num) IN 1..(m:num) * (n:num) + 1 /\
                   (m:num) + 1 <= (t:num->num) (i:num) [15];
        !(i:num).
            (m:num) + 1 <= (t:num->num) (i:num)
            ==> (i:num) IN 1..(m:num) * (n:num) + 1
            ==> (?(s:num->bool).
                     (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                     (s:num->bool) HAS_SIZE (m:num) + 1 /\
                     (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                     (f:num->real)
                     (real_le:real->real->bool)
                     (s:num->bool)) \/
                (?(s:num->bool).
                     (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                     (s:num->bool) HAS_SIZE (n:num) + 1 /\
                     (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                     (f:num->real)
                     (real_ge:real->real->bool)
                     (s:num->bool)) [16]
        proof
          let i be num;
          assume (m:num) + 1 <= (t:num->num) (i:num) [17];
          assume (i:num) IN 1..(m:num) * (n:num) + 1 [18];
          !(s:num->bool).
              (!(j:num).
                   (j:num) IN (s:num->bool) ==> (i:num) <= (j:num))
              ==> (i:num) IN (s:num->bool)
              ==> (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                  (f:num->real)
                  (real_le:real->real->bool)
                  (s:num->bool)
              ==> (s:num->bool) HAS_SIZE (t:num->num) (i:num)
              ==> (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1
              ==> (?(s':num->bool).
                       (s':num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                       (s':num->bool) HAS_SIZE (m:num) + 1 /\
                       (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                       (f:num->real)
                       (real_le:real->real->bool)
                       (s':num->bool)) \/
                  (?(s':num->bool).
                       (s':num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                       (s':num->bool) HAS_SIZE (n:num) + 1 /\
                       (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                       (f:num->real)
                       (real_ge:real->real->bool)
                       (s':num->bool)) [19]
          proof
            let s be num->bool;
            assume !(j:num).
                       (j:num) IN (s:num->bool) ==> (i:num) <= (j:num) [20];
            assume (i:num) IN (s:num->bool) [21];
            assume (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                   (f:num->real)
                   (real_le:real->real->bool)
                   (s:num->bool) [22];
            assume (s:num->bool) HAS_SIZE (t:num->num) (i:num) [23];
            assume (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 [24];
            ((FINITE:(num->bool)->bool) (s:num->bool)
             ==> (!(n':num).
                      (n':num) <= (CARD:(num->bool)->num) (s:num->bool)
                      ==> (?(t:num->bool).
                               (t:num->bool) SUBSET (s:num->bool) /\
                               (t:num->bool) HAS_SIZE (n':num))))
            ==> (?(s':num->bool).
                     (s':num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                     (s':num->bool) HAS_SIZE (m:num) + 1 /\
                     (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                     (f:num->real)
                     (real_le:real->real->bool)
                     (s':num->bool)) \/
                (?(s':num->bool).
                     (s':num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                     (s':num->bool) HAS_SIZE (n:num) + 1 /\
                     (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                     (f:num->real)
                     (real_ge:real->real->bool)
                     (s':num->bool)) [25]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [HAS_SIZE; MONO_ON_SUBSET; SUBSET_TRANS]),18,17,24,23,22,21,20;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "s:num->bool") CHOOSE_SUBSET)),18,17,24,23,22,21,20,25;
          (?(s:num->bool).
               (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
               (s:num->bool) HAS_SIZE (t:num->num) (i:num) /\
               (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
               (f:num->real)
               (real_le:real->real->bool)
               (s:num->bool) /\
               (i:num) IN (s:num->bool) /\
               (!(j:num).
                    (j:num) IN (s:num->bool) ==> (i:num) <= (j:num))) /\
          (!(l:num).
               (?(s:num->bool).
                    (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                    (s:num->bool) HAS_SIZE (l:num) /\
                    (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                    (f:num->real)
                    (real_le:real->real->bool)
                    (s:num->bool) /\
                    (i:num) IN (s:num->bool) /\
                    (!(j:num).
                         (j:num) IN (s:num->bool)
                         ==> (i:num) <= (j:num)))
               ==> (l:num) <= (t:num->num) (i:num))
          ==> (?(s:num->bool).
                   (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                   (s:num->bool) HAS_SIZE (m:num) + 1 /\
                   (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                   (f:num->real)
                   (real_le:real->real->bool)
                   (s:num->bool)) \/
              (?(s:num->bool).
                   (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                   (s:num->bool) HAS_SIZE (n:num) + 1 /\
                   (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                   (f:num->real)
                   (real_ge:real->real->bool)
                   (s:num->bool)) [26]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_THEN (parse_term "s:num->bool") STRIP_ASSUME_TAC) CONJUNCT1)),18,17,19;
          ((i:num) IN 1..(m:num) * (n:num) + 1
           ==> (?(s:num->bool).
                    (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                    (s:num->bool) HAS_SIZE (t:num->num) (i:num) /\
                    (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                    (f:num->real)
                    (real_le:real->real->bool)
                    (s:num->bool) /\
                    (i:num) IN (s:num->bool) /\
                    (!(j:num).
                         (j:num) IN (s:num->bool)
                         ==> (i:num) <= (j:num))) /\
               (!(l:num).
                    (?(s:num->bool).
                         (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                         (s:num->bool) HAS_SIZE (l:num) /\
                         (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                         (f:num->real)
                         (real_le:real->real->bool)
                         (s:num->bool) /\
                         (i:num) IN (s:num->bool) /\
                         (!(j:num).
                              (j:num) IN (s:num->bool)
                              ==> (i:num) <= (j:num)))
                    ==> (l:num) <= (t:num->num) (i:num)))
          ==> (?(s:num->bool).
                   (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                   (s:num->bool) HAS_SIZE (m:num) + 1 /\
                   (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                   (f:num->real)
                   (real_le:real->real->bool)
                   (s:num->bool)) \/
              (?(s:num->bool).
                   (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                   (s:num->bool) HAS_SIZE (n:num) + 1 /\
                   (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                   (f:num->real)
                   (real_ge:real->real->bool)
                   (s:num->bool)) [27]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),18,17,26;
        qed
          by MIZ3_HOL_BRANCHES ["*"; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "i:num")))),13,18,17,27;
      qed
        by MIZ3_HOL_BRANCHES ["*"; ""] 1 (FIRST_X_ASSUM (X_CHOOSE_THEN (parse_term "i:num") STRIP_ASSUME_TAC)),13,15,16;
      ~(?(i:num).
            (i:num) IN 1..(m:num) * (n:num) + 1 /\
            (m:num) + 1 <= (t:num->num) (i:num))
      ==> (?(s:num->bool).
               (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
               (s:num->bool) HAS_SIZE (m:num) + 1 /\
               (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
               (f:num->real)
               (real_le:real->real->bool)
               (s:num->bool)) \/
          (?(s:num->bool).
               (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
               (s:num->bool) HAS_SIZE (n:num) + 1 /\
               (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
               (f:num->real)
               (real_ge:real->real->bool)
               (s:num->bool)) [28]
      proof
        assume ~(?(i:num).
                     (i:num) IN 1..(m:num) * (n:num) + 1 /\
                     (m:num) + 1 <= (t:num->num) (i:num)) [29];
        !(i:num).
            ((i:num) IN 1..(m:num) * (n:num) + 1
             ==> (?(s:num->bool).
                      (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                      (s:num->bool) HAS_SIZE (t:num->num) (i:num) /\
                      (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                      (f:num->real)
                      (real_le:real->real->bool)
                      (s:num->bool) /\
                      (i:num) IN (s:num->bool) /\
                      (!(j:num).
                           (j:num) IN (s:num->bool)
                           ==> (i:num) <= (j:num))) /\
                 (!(l:num).
                      (?(s:num->bool).
                           (s:num->bool) SUBSET
                           1..(m:num) * (n:num) + 1 /\
                           (s:num->bool) HAS_SIZE (l:num) /\
                           (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                           (f:num->real)
                           (real_le:real->real->bool)
                           (s:num->bool) /\
                           (i:num) IN (s:num->bool) /\
                           (!(j:num).
                                (j:num) IN (s:num->bool)
                                ==> (i:num) <= (j:num)))
                      ==> (l:num) <= (t:num->num) (i:num)))
            ==> (i:num) IN 1..(m:num) * (n:num) + 1
            ==> 1 <= (t:num->num) (i:num) /\
                (t:num->num) (i:num) <= (m:num) [30]
        proof
          let i be num;
          (i:num) IN 1..(m:num) * (n:num) + 1
          ==> ((i:num) IN 1..(m:num) * (n:num) + 1
               ==> (?(s:num->bool).
                        (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                        (s:num->bool) HAS_SIZE (t:num->num) (i:num) /\
                        (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                        (f:num->real)
                        (real_le:real->real->bool)
                        (s:num->bool) /\
                        (i:num) IN (s:num->bool) /\
                        (!(j:num).
                             (j:num) IN (s:num->bool)
                             ==> (i:num) <= (j:num))) /\
                   (!(l:num).
                        (?(s:num->bool).
                             (s:num->bool) SUBSET
                             1..(m:num) * (n:num) + 1 /\
                             (s:num->bool) HAS_SIZE (l:num) /\
                             (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                             (f:num->real)
                             (real_le:real->real->bool)
                             (s:num->bool) /\
                             (i:num) IN (s:num->bool) /\
                             (!(j:num).
                                  (j:num) IN (s:num->bool)
                                  ==> (i:num) <= (j:num)))
                        ==> (l:num) <= (t:num->num) (i:num)))
          ==> 1 <= (t:num->num) (i:num) /\
              (t:num->num) (i:num) <= (m:num) [31]
          proof
            assume (i:num) IN 1..(m:num) * (n:num) + 1 [32];
            ((?(s:num->bool).
                  (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                  (s:num->bool) HAS_SIZE 1 /\
                  (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                  (f:num->real)
                  (real_le:real->real->bool)
                  (s:num->bool) /\
                  (i:num) IN (s:num->bool) /\
                  (!(j:num).
                       (j:num) IN (s:num->bool) ==> (i:num) <= (j:num)))
             ==> 1 <= (t:num->num) (i:num))
            ==> 1 <= (t:num->num) (i:num) /\
                (t:num->num) (i:num) <= (m:num) [33]
            proof
              assume (?(s:num->bool).
                          (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                          (s:num->bool) HAS_SIZE 1 /\
                          (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                          (f:num->real)
                          (real_le:real->real->bool)
                          (s:num->bool) /\
                          (i:num) IN (s:num->bool) /\
                          (!(j:num).
                               (j:num) IN (s:num->bool)
                               ==> (i:num) <= (j:num)))
                     ==> 1 <= (t:num->num) (i:num) [34];
              (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
              (f:num->real)
              (real_le:real->real->bool)
              {(i:num)} [35]
                by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [mono_on; IN_SING; REAL_LE_REFL]),29,32;
              ((FINITE:(num->bool)->bool) {} /\
               (CARD:(num->bool)->num) {(i:num)} = 1) /\
              (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
              (f:num->real)
              (real_le:real->real->bool)
              {(i:num)} [36]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [FINITE_RULES; CARD_CLAUSES; NOT_IN_EMPTY; ARITH]),29,32,35;
              {(i:num)} SUBSET 1..(m:num) * (n:num) + 1 /\
              {(i:num)} HAS_SIZE 1 /\
              (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
              (f:num->real)
              (real_le:real->real->bool)
              {(i:num)} /\
              (i:num) IN {(i:num)} /\
              (!(j:num). (j:num) IN {(i:num)} ==> (i:num) <= (j:num)) [37]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [SUBSET; IN_SING; LE_REFL; HAS_SIZE; FINITE_INSERT]),29,32,36;
              ?(s:num->bool).
                  (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                  (s:num->bool) HAS_SIZE 1 /\
                  (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                  (f:num->real)
                  (real_le:real->real->bool)
                  (s:num->bool) /\
                  (i:num) IN (s:num->bool) /\
                  (!(j:num).
                       (j:num) IN (s:num->bool) ==> (i:num) <= (j:num)) [38]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "{i:num}")),29,32,37;
              1 <= (t:num->num) (i:num) [39]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),29,32,34,38;
              (t:num->num) (i:num) <= (m:num) [40]
                by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [ARITH_RULE (parse_term "~(m + 1 <= n) ==> n <= m")]),29,32,34;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),29,32,34,39,40;
            (?(s:num->bool).
                 (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                 (s:num->bool) HAS_SIZE (t:num->num) (i:num) /\
                 (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                 (f:num->real)
                 (real_le:real->real->bool)
                 (s:num->bool) /\
                 (i:num) IN (s:num->bool) /\
                 (!(j:num).
                      (j:num) IN (s:num->bool) ==> (i:num) <= (j:num))) /\
            (!(l:num).
                 (?(s:num->bool).
                      (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                      (s:num->bool) HAS_SIZE (l:num) /\
                      (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                      (f:num->real)
                      (real_le:real->real->bool)
                      (s:num->bool) /\
                      (i:num) IN (s:num->bool) /\
                      (!(j:num).
                           (j:num) IN (s:num->bool)
                           ==> (i:num) <= (j:num)))
                 ==> (l:num) <= (t:num->num) (i:num))
            ==> 1 <= (t:num->num) (i:num) /\
                (t:num->num) (i:num) <= (m:num) [41]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC (SPEC (parse_term "1"))) CONJUNCT2)),29,32,33;
          qed
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),29,32,41;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (fun th -> then_ DISCH_TAC (MP_TAC th))),29,31;
        !(i:num).
            (i:num) IN 1..(m:num) * (n:num) + 1
            ==> 1 <= (t:num->num) (i:num) /\
                (t:num->num) (i:num) <= (m:num) [42]
          by MIZ3_HOL_BRANCHES ["*"; ""] 1 (FIRST_X_ASSUM (fun th -> then_ (MP_TAC th) (MATCH_MP_TAC MONO_FORALL))),13,29,30;
        (!(i:num).
             (i:num) IN 1..(m:num) * (n:num) + 1
             ==> 1 <= (t:num->num) (i:num) /\
                 (t:num->num) (i:num) <= (m:num))
        ==> (?(s:num->bool).
                 (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                 (s:num->bool) HAS_SIZE (m:num) + 1 /\
                 (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                 (f:num->real)
                 (real_le:real->real->bool)
                 (s:num->bool)) \/
            (?(s:num->bool).
                 (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                 (s:num->bool) HAS_SIZE (n:num) + 1 /\
                 (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                 (f:num->real)
                 (real_ge:real->real->bool)
                 (s:num->bool)) [43]
        proof
          assume !(i:num).
                     (i:num) IN 1..(m:num) * (n:num) + 1
                     ==> 1 <= (t:num->num) (i:num) /\
                         (t:num->num) (i:num) <= (m:num) [44];
          !(x:num).
              (x:num) IN 1..(m:num) * (n:num) + 1
              ==> (t:num->num) (x:num) IN 1..(m:num) [45]
            by MIZ3_HOL_CONTEXT ["*"; ""; ""] (ASM_MESON_TAC [IN_NUMSEG]),13,29,44;
          (IMAGE:(num->num)->(num->bool)->num->bool) (t:num->num)
          (1..(m:num) * (n:num) + 1) SUBSET
          1..(m:num) [46]
            by MIZ3_HOL_BRANCHES ["*"; ""; ""] 1 (ASM_REWRITE_TAC [SUBSET; FORALL_IN_IMAGE]),13,29,44,45;
          (IMAGE:(num->num)->(num->bool)->num->bool) (t:num->num)
          (1..(m:num) * (n:num) + 1) SUBSET
          1..(m:num) /\
          (FINITE:(num->bool)->bool) (1..(m:num)) [47]
            by MIZ3_HOL_BRANCHES ["*"; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG]),13,29,44,46;
          (CARD:(num->bool)->num)
          ((IMAGE:(num->num)->(num->bool)->num->bool) (t:num->num)
          (1..(m:num) * (n:num) + 1)) <=
          (CARD:(num->bool)->num) (1..(m:num)) [48]
            by MIZ3_HOL_BRANCHES ["*"; ""; ""] 1 (MATCH_MP_TAC CARD_SUBSET),13,29,44,47;
          (n:num) = 0 \/
          (CARD:(num->bool)->num)
          ((IMAGE:(num->num)->(num->bool)->num->bool) (t:num->num)
          (1..(m:num) * (n:num) + 1)) <=
          (CARD:(num->bool)->num) (1..(m:num)) [49]
            by MIZ3_HOL_BRANCHES ["*"; ""; ""] 1 (DISJ2_TAC),13,29,44,48;
          (n:num) *
          (CARD:(num->bool)->num)
          ((IMAGE:(num->num)->(num->bool)->num->bool) (t:num->num)
          (1..(m:num) * (n:num) + 1)) <=
          (n:num) * (CARD:(num->bool)->num) (1..(m:num)) [50]
            by MIZ3_HOL_BRANCHES ["*"; ""; ""] 1 (REWRITE_TAC [LE_MULT_LCANCEL]),13,29,44,49;
          (n:num) * (m:num) < (m:num) * (n:num) + 1 [51]
            by MIZ3_HOL_CONTEXT ["*"; ""; ""] (ARITH_TAC),13,29,44;
          (n:num) * (CARD:(num->bool)->num) (1..(m:num)) <
          (m:num) * (n:num) + 1 [52]
            by MIZ3_HOL_BRANCHES ["*"; ""; ""] 1 (REWRITE_TAC [CARD_NUMSEG_1]),13,29,44,51;
          (n:num) *
          (CARD:(num->bool)->num)
          ((IMAGE:(num->num)->(num->bool)->num->bool) (t:num->num)
          (1..(m:num) * (n:num) + 1)) <=
          (n:num) * (CARD:(num->bool)->num) (1..(m:num)) /\
          (n:num) * (CARD:(num->bool)->num) (1..(m:num)) <
          (m:num) * (n:num) + 1 [53]
            by MIZ3_HOL_BRANCHES ["*"; ""; ""] 2 (CONJ_TAC),13,29,44,50,52;
          ?(n':num).
              (n:num) *
              (CARD:(num->bool)->num)
              ((IMAGE:(num->num)->(num->bool)->num->bool) (t:num->num)
              (1..(m:num) * (n:num) + 1)) <=
              (n':num) /\
              (n':num) < (m:num) * (n:num) + 1 [54]
            by MIZ3_HOL_BRANCHES ["*"; ""; ""] 1 (EXISTS_TAC (parse_term "n * CARD(1..m)")),13,29,44,53;
          (n:num) *
          (CARD:(num->bool)->num)
          ((IMAGE:(num->num)->(num->bool)->num->bool) (t:num->num)
          (1..(m:num) * (n:num) + 1)) <
          (m:num) * (n:num) + 1 [55]
            by MIZ3_HOL_BRANCHES ["*"; ""; ""] 1 (MATCH_MP_TAC LET_TRANS),13,29,44,54;
          (FINITE:(num->bool)->bool) (1..(m:num) * (n:num) + 1) /\
          (((n:num) + 1) - 1) *
          (CARD:(num->bool)->num)
          ((IMAGE:(num->num)->(num->bool)->num->bool) (t:num->num)
          (1..(m:num) * (n:num) + 1)) <
          (CARD:(num->bool)->num) (1..(m:num) * (n:num) + 1) [56]
            by MIZ3_HOL_BRANCHES ["*"; ""; ""] 1 (REWRITE_TAC [FINITE_NUMSEG; CARD_NUMSEG_1; ADD_SUB]),13,29,44,55;
          ?(s:num->bool) (k:num).
              (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
              (s:num->bool) HAS_SIZE (n:num) + 1 /\
              (!(i:num).
                   (i:num) IN (s:num->bool)
                   ==> (t:num->num) (i:num) = (k:num)) [57]
            by MIZ3_HOL_BRANCHES ["*"; ""; ""] 1 (MATCH_MP_TAC PIGEONHOLE_LEMMA),13,29,44,56;
          !(u:num->bool).
              (?(k:num).
                   (u:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                   (u:num->bool) HAS_SIZE (n:num) + 1 /\
                   (!(i:num).
                        (i:num) IN (u:num->bool)
                        ==> (t:num->num) (i:num) = (k:num)))
              ==> (u:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                  (u:num->bool) HAS_SIZE (n:num) + 1 /\
                  (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                  (f:num->real)
                  (real_ge:real->real->bool)
                  (u:num->bool) [58]
          proof
            let u be num->bool;
            !(k:num).
                (!(i:num).
                     (i:num) IN (u:num->bool)
                     ==> (t:num->num) (i:num) = (k:num))
                ==> (u:num->bool) HAS_SIZE (n:num) + 1
                ==> (u:num->bool) SUBSET 1..(m:num) * (n:num) + 1
                ==> (u:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                    (u:num->bool) HAS_SIZE (n:num) + 1 /\
                    (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                    (f:num->real)
                    (real_ge:real->real->bool)
                    (u:num->bool) [59]
            proof
              let k be num;
              assume !(i:num).
                         (i:num) IN (u:num->bool)
                         ==> (t:num->num) (i:num) = (k:num) [60];
              assume (u:num->bool) HAS_SIZE (n:num) + 1 [61];
              assume (u:num->bool) SUBSET 1..(m:num) * (n:num) + 1 [62];
              !(i:num) (j:num).
                  (i:num) IN (u:num->bool) /\
                  (j:num) IN (u:num->bool) /\
                  (i:num) <= (j:num)
                  ==> (real_ge:real->real->bool)
                      ((f:num->real) (i:num))
                      ((f:num->real) (j:num)) [63]
              proof
                let i j be num;
                (i:num) < (j:num)
                ==> (j:num) IN (u:num->bool)
                ==> (i:num) IN (u:num->bool)
                ==> (real_le:real->real->bool) ((f:num->real) (j:num))
                    ((f:num->real) (i:num)) [64]
                proof
                  assume (i:num) < (j:num) [65];
                  assume (j:num) IN (u:num->bool) [66];
                  assume (i:num) IN (u:num->bool) [67];
                  (j:num) IN 1..(m:num) * (n:num) + 1 [68]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET]),29,44,62,61,60,67,66,65;
                  !(s:num->bool).
                      (!(j':num).
                           (j':num) IN (s:num->bool)
                           ==> (j:num) <= (j':num))
                      ==> (j:num) IN (s:num->bool)
                      ==> (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                          (f:num->real)
                          (real_le:real->real->bool)
                          (s:num->bool)
                      ==> (s:num->bool) HAS_SIZE (t:num->num) (j:num)
                      ==> (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1
                      ==> ((i:num) IN 1..(m:num) * (n:num) + 1
                           ==> (?(s':num->bool).
                                    (s':num->bool) SUBSET
                                    1..(m:num) * (n:num) + 1 /\
                                    (s':num->bool) HAS_SIZE
                                    (t:num->num) (i:num) /\
                                    (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                                    (f:num->real)
                                    (real_le:real->real->bool)
                                    (s':num->bool) /\
                                    (i:num) IN (s':num->bool) /\
                                    (!(j':num).
                                         (j':num) IN (s':num->bool)
                                         ==> (i:num) <= (j':num))) /\
                               (!(l:num).
                                    (?(s':num->bool).
                                         (s':num->bool) SUBSET
                                         1..(m:num) * (n:num) + 1 /\
                                         (s':num->bool) HAS_SIZE
                                         (l:num) /\
                                         (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                                         (f:num->real)
                                         (real_le:real->real->bool)
                                         (s':num->bool) /\
                                         (i:num) IN (s':num->bool) /\
                                         (!(j':num).
                                              (j':num) IN
                                              (s':num->bool)
                                              ==> (i:num) <= (j':num)))
                                    ==> (l:num) <= (t:num->num) (i:num)))
                      ==> (real_le:real->real->bool)
                          ((f:num->real) (j:num))
                          ((f:num->real) (i:num)) [69]
                  proof
                    let s be num->bool;
                    assume !(j':num).
                               (j':num) IN (s:num->bool)
                               ==> (j:num) <= (j':num) [70];
                    assume (j:num) IN (s:num->bool) [71];
                    assume (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                           (f:num->real)
                           (real_le:real->real->bool)
                           (s:num->bool) [72];
                    assume (s:num->bool) HAS_SIZE (t:num->num) (j:num) [73];
                    assume (s:num->bool) SUBSET
                           1..(m:num) * (n:num) + 1 [74];
                    (i:num) IN 1..(m:num) * (n:num) + 1 [75]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUBSET]),29,44,62,61,60,67,66,65,74,73,72,71,70;
                    (real_lt:real->real->bool) ((f:num->real) (i:num))
                    ((f:num->real) (j:num))
                    ==> (?(s:num->bool).
                             (s:num->bool) SUBSET
                             1..(m:num) * (n:num) + 1 /\
                             (s:num->bool) HAS_SIZE (k:num) + 1 /\
                             (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                             (f:num->real)
                             (real_le:real->real->bool)
                             (s:num->bool) /\
                             (i:num) IN (s:num->bool) /\
                             (!(j':num).
                                  (j':num) IN (s:num->bool)
                                  ==> (i:num) <= (j':num))) [76]
                    proof
                      assume (real_lt:real->real->bool)
                             ((f:num->real) (i:num))
                             ((f:num->real) (j:num)) [77];
                      (i:num) INSERT (s:num->bool) SUBSET
                      1..(m:num) * (n:num) + 1 [78]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),29,44,62,61,60,67,66,65,74,73,72,71,70,77;
                      ?(a:num) (t:num->bool).
                          (t:num->bool) HAS_SIZE (k:num) /\
                          ~((a:num) IN (t:num->bool)) /\
                          (i:num) INSERT (s:num->bool) =
                          (a:num) INSERT (t:num->bool) [79]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [NOT_LT]),29,44,62,61,60,67,66,65,74,73,72,71,70,77;
                      (i:num) INSERT (s:num->bool) HAS_SIZE (k:num) + 1 [80]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [HAS_SIZE_CLAUSES; GSYM ADD1]),29,44,62,61,60,67,66,65,74,73,72,71,70,77,79;
                      (real_lt:real->real->bool)
                      ((f:num->real) (i:num))
                      ((f:num->real) (j:num))
                      ==> (!(j':num).
                               (j':num) IN (s:num->bool)
                               ==> (j:num) <= (j':num))
                      ==> (j:num) IN (s:num->bool)
                      ==> (!(i':num) (j':num).
                               (i':num) IN (s:num->bool) /\
                               (j':num) IN (s:num->bool) /\
                               (i':num) <= (j':num)
                               ==> (real_le:real->real->bool)
                                   ((f:num->real) (i':num))
                                   ((f:num->real) (j':num)))
                      ==> (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                          (f:num->real)
                          (real_le:real->real->bool)
                          ((i:num) INSERT (s:num->bool)) [81]
                      proof
                        assume (real_lt:real->real->bool)
                               ((f:num->real) (i:num))
                               ((f:num->real) (j:num)) [82];
                        assume !(j':num).
                                   (j':num) IN (s:num->bool)
                                   ==> (j:num) <= (j':num) [83];
                        assume (j:num) IN (s:num->bool) [84];
                        assume !(i:num) (j:num).
                                   (i:num) IN (s:num->bool) /\
                                   (j:num) IN (s:num->bool) /\
                                   (i:num) <= (j:num)
                                   ==> (real_le:real->real->bool)
                                       ((f:num->real) (i:num))
                                       ((f:num->real) (j:num)) [85];
                        !(i':num) (j:num).
                            ((i':num) = (i:num) \/
                             (i':num) IN (s:num->bool)) /\
                            ((j:num) = (i:num) \/
                             (j:num) IN (s:num->bool)) /\
                            (i':num) <= (j:num)
                            ==> (real_le:real->real->bool)
                                ((f:num->real) (i':num))
                                ((f:num->real) (j:num)) [86]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC
  [REAL_LE_REFL; REAL_LE_TRANS; REAL_LT_IMP_LE; NOT_LE; LT_REFL; LE_TRANS]),29,44,62,61,60,67,66,65,74,73,85,84,83,82;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [mono_on; IN_INSERT]),29,44,62,61,60,67,66,65,74,73,85,84,83,82,86;
                      (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                      (f:num->real)
                      (real_le:real->real->bool)
                      ((i:num) INSERT (s:num->bool)) [87]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [mono_on])),29,44,62,61,60,67,66,65,74,73,72,71,70,77,81;
                      (i:num) IN (i:num) INSERT (s:num->bool) [88]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [IN_INSERT]),29,44,62,61,60,67,66,65,74,73,72,71,70,77;
                      !(j:num).
                          (j:num) IN (i:num) INSERT (s:num->bool)
                          ==> (i:num) <= (j:num) [89]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_INSERT; LE_REFL; LT_IMP_LE; LE_TRANS]),29,44,62,61,60,67,66,65,74,73,72,71,70,77;
                      (i:num) INSERT (s:num->bool) SUBSET
                      1..(m:num) * (n:num) + 1 /\
                      (i:num) INSERT (s:num->bool) HAS_SIZE (k:num) + 1 /\
                      (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                      (f:num->real)
                      (real_le:real->real->bool)
                      ((i:num) INSERT (s:num->bool)) /\
                      (i:num) IN (i:num) INSERT (s:num->bool) /\
                      (!(j:num).
                           (j:num) IN (i:num) INSERT (s:num->bool)
                           ==> (i:num) <= (j:num)) [90]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 5 (REPEAT CONJ_TAC),29,44,62,61,60,67,66,65,74,73,72,71,70,77,78,80,87,88,89;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(i:num) INSERT s")),29,44,62,61,60,67,66,65,74,73,72,71,70,77,90;
                    ~(?(s:num->bool).
                          (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                          (s:num->bool) HAS_SIZE (k:num) + 1 /\
                          (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                          (f:num->real)
                          (real_le:real->real->bool)
                          (s:num->bool) /\
                          (i:num) IN (s:num->bool) /\
                          (!(j':num).
                               (j':num) IN (s:num->bool)
                               ==> (i:num) <= (j':num)))
                    ==> ~(real_lt:real->real->bool)
                         ((f:num->real) (i:num))
                         ((f:num->real) (j:num)) [91]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONTRAPOS_THM]),29,44,62,61,60,67,66,65,74,73,72,71,70,76;
                    ((?(s:num->bool).
                          (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                          (s:num->bool) HAS_SIZE (k:num) + 1 /\
                          (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                          (f:num->real)
                          (real_le:real->real->bool)
                          (s:num->bool) /\
                          (i:num) IN (s:num->bool) /\
                          (!(j':num).
                               (j':num) IN (s:num->bool)
                               ==> (i:num) <= (j':num)))
                     ==> (k:num) + 1 <= (t:num->num) (i:num))
                    ==> (real_le:real->real->bool)
                        ((f:num->real) (j:num))
                        ((f:num->real) (i:num)) [92]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "~(k + 1 <= k)"); GSYM REAL_NOT_LT]),29,44,62,61,60,67,66,65,74,73,72,71,70,91;
                    (?(s:num->bool).
                         (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                         (s:num->bool) HAS_SIZE (t:num->num) (i:num) /\
                         (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                         (f:num->real)
                         (real_le:real->real->bool)
                         (s:num->bool) /\
                         (i:num) IN (s:num->bool) /\
                         (!(j':num).
                              (j':num) IN (s:num->bool)
                              ==> (i:num) <= (j':num))) /\
                    (!(l:num).
                         (?(s:num->bool).
                              (s:num->bool) SUBSET
                              1..(m:num) * (n:num) + 1 /\
                              (s:num->bool) HAS_SIZE (l:num) /\
                              (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                              (f:num->real)
                              (real_le:real->real->bool)
                              (s:num->bool) /\
                              (i:num) IN (s:num->bool) /\
                              (!(j':num).
                                   (j':num) IN (s:num->bool)
                                   ==> (i:num) <= (j':num)))
                         ==> (l:num) <= (t:num->num) (i:num))
                    ==> (real_le:real->real->bool)
                        ((f:num->real) (j:num))
                        ((f:num->real) (i:num)) [93]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) ((o) MP_TAC (SPEC (parse_term "k + 1"))) CONJUNCT2)),29,44,62,61,60,67,66,65,74,73,72,71,70,92;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),29,44,62,61,60,67,66,65,74,73,72,71,70,75,93;
                  (?(s:num->bool).
                       (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                       (s:num->bool) HAS_SIZE (t:num->num) (j:num) /\
                       (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                       (f:num->real)
                       (real_le:real->real->bool)
                       (s:num->bool) /\
                       (j:num) IN (s:num->bool) /\
                       (!(j':num).
                            (j':num) IN (s:num->bool)
                            ==> (j:num) <= (j':num))) /\
                  (!(l:num).
                       (?(s:num->bool).
                            (s:num->bool) SUBSET
                            1..(m:num) * (n:num) + 1 /\
                            (s:num->bool) HAS_SIZE (l:num) /\
                            (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                            (f:num->real)
                            (real_le:real->real->bool)
                            (s:num->bool) /\
                            (j:num) IN (s:num->bool) /\
                            (!(j':num).
                                 (j':num) IN (s:num->bool)
                                 ==> (j:num) <= (j':num)))
                       ==> (l:num) <= (t:num->num) (j:num))
                  ==> ((i:num) IN 1..(m:num) * (n:num) + 1
                       ==> (?(s:num->bool).
                                (s:num->bool) SUBSET
                                1..(m:num) * (n:num) + 1 /\
                                (s:num->bool) HAS_SIZE
                                (t:num->num) (i:num) /\
                                (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                                (f:num->real)
                                (real_le:real->real->bool)
                                (s:num->bool) /\
                                (i:num) IN (s:num->bool) /\
                                (!(j':num).
                                     (j':num) IN (s:num->bool)
                                     ==> (i:num) <= (j':num))) /\
                           (!(l:num).
                                (?(s:num->bool).
                                     (s:num->bool) SUBSET
                                     1..(m:num) * (n:num) + 1 /\
                                     (s:num->bool) HAS_SIZE (l:num) /\
                                     (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                                     (f:num->real)
                                     (real_le:real->real->bool)
                                     (s:num->bool) /\
                                     (i:num) IN (s:num->bool) /\
                                     (!(j':num).
                                          (j':num) IN (s:num->bool)
                                          ==> (i:num) <= (j':num)))
                                ==> (l:num) <= (t:num->num) (i:num)))
                  ==> (real_le:real->real->bool)
                      ((f:num->real) (j:num))
                      ((f:num->real) (i:num)) [94]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) (X_CHOOSE_THEN (parse_term "s:num->bool") STRIP_ASSUME_TAC) CONJUNCT1)),29,44,62,61,60,67,66,65,69;
                  ((j:num) IN 1..(m:num) * (n:num) + 1
                   ==> (?(s:num->bool).
                            (s:num->bool) SUBSET
                            1..(m:num) * (n:num) + 1 /\
                            (s:num->bool) HAS_SIZE (t:num->num) (j:num) /\
                            (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                            (f:num->real)
                            (real_le:real->real->bool)
                            (s:num->bool) /\
                            (j:num) IN (s:num->bool) /\
                            (!(j':num).
                                 (j':num) IN (s:num->bool)
                                 ==> (j:num) <= (j':num))) /\
                       (!(l:num).
                            (?(s:num->bool).
                                 (s:num->bool) SUBSET
                                 1..(m:num) * (n:num) + 1 /\
                                 (s:num->bool) HAS_SIZE (l:num) /\
                                 (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                                 (f:num->real)
                                 (real_le:real->real->bool)
                                 (s:num->bool) /\
                                 (j:num) IN (s:num->bool) /\
                                 (!(j':num).
                                      (j':num) IN (s:num->bool)
                                      ==> (j:num) <= (j':num)))
                            ==> (l:num) <= (t:num->num) (j:num)))
                  ==> ((i:num) IN 1..(m:num) * (n:num) + 1
                       ==> (?(s:num->bool).
                                (s:num->bool) SUBSET
                                1..(m:num) * (n:num) + 1 /\
                                (s:num->bool) HAS_SIZE
                                (t:num->num) (i:num) /\
                                (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                                (f:num->real)
                                (real_le:real->real->bool)
                                (s:num->bool) /\
                                (i:num) IN (s:num->bool) /\
                                (!(j':num).
                                     (j':num) IN (s:num->bool)
                                     ==> (i:num) <= (j':num))) /\
                           (!(l:num).
                                (?(s:num->bool).
                                     (s:num->bool) SUBSET
                                     1..(m:num) * (n:num) + 1 /\
                                     (s:num->bool) HAS_SIZE (l:num) /\
                                     (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                                     (f:num->real)
                                     (real_le:real->real->bool)
                                     (s:num->bool) /\
                                     (i:num) IN (s:num->bool) /\
                                     (!(j':num).
                                          (j':num) IN (s:num->bool)
                                          ==> (i:num) <= (j':num)))
                                ==> (l:num) <= (t:num->num) (i:num)))
                  ==> (real_le:real->real->bool)
                      ((f:num->real) (j:num))
                      ((f:num->real) (i:num)) [95]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),29,44,62,61,60,67,66,65,68,94;
                  (real_le:real->real->bool) ((f:num->real) (j:num))
                  ((f:num->real) (i:num)) [96]
                    by MIZ3_HOL_BRANCHES ["*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REMOVE_THEN "*"
  (fun th ->
     then_ (MP_TAC (SPEC (parse_term "i:num") th))
       (MP_TAC (SPEC (parse_term "j:num") th)))),13,29,44,62,61,60,67,66,65,95;
                qed
                  by MIZ3_HOL_BRANCHES ["*"; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [REAL_LE_REFL]),13,29,44,62,61,60,67,66,65,96;
                (i:num) = (j:num)
                ==> (j:num) IN (u:num->bool)
                ==> (i:num) IN (u:num->bool)
                ==> (real_le:real->real->bool) ((f:num->real) (j:num))
                    ((f:num->real) (i:num)) [97]
                proof
                  assume (i:num) = (j:num) [98];
                  assume (j:num) IN (u:num->bool) [99];
                  assume (i:num) IN (u:num->bool) [100];
                qed
                  by MIZ3_HOL_CONTEXT ["*"; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [REAL_LE_REFL]),13,29,44,62,61,60,100,99,98;
                (i:num) IN (u:num->bool) /\
                (j:num) IN (u:num->bool) /\
                ((i:num) < (j:num) \/ (i:num) = (j:num))
                ==> (real_le:real->real->bool) ((f:num->real) (j:num))
                    ((f:num->real) (i:num)) [101]
                  by MIZ3_HOL_BRANCHES ["*"; ""; ""; ""; ""; ""] 2 (STRIP_TAC),13,29,44,62,61,60,64,97;
              qed
                by MIZ3_HOL_BRANCHES ["*"; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_LT; real_ge]),13,29,44,62,61,60,101;
            qed
              by MIZ3_HOL_BRANCHES ["*"; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [mono_on]),13,29,44,62,61,60,63;
          qed
            by MIZ3_HOL_BRANCHES ["*"; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "k:num") STRIP_ASSUME_TAC)),13,29,44,59;
          !(s:num->bool).
              (?(k:num).
                   (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                   (s:num->bool) HAS_SIZE (n:num) + 1 /\
                   (!(i:num).
                        (i:num) IN (s:num->bool)
                        ==> (t:num->num) (i:num) = (k:num)))
              ==> (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                  (s:num->bool) HAS_SIZE (n:num) + 1 /\
                  (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                  (f:num->real)
                  (real_ge:real->real->bool)
                  (s:num->bool) [102]
            by MIZ3_HOL_BRANCHES ["*"; ""; ""] 1 (X_GEN_TAC (parse_term "u:num->bool")),13,29,44,58;
          (?(s:num->bool) (k:num).
               (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
               (s:num->bool) HAS_SIZE (n:num) + 1 /\
               (!(i:num).
                    (i:num) IN (s:num->bool)
                    ==> (t:num->num) (i:num) = (k:num)))
          ==> (?(s:num->bool).
                   (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                   (s:num->bool) HAS_SIZE (n:num) + 1 /\
                   (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                   (f:num->real)
                   (real_ge:real->real->bool)
                   (s:num->bool)) [103]
            by MIZ3_HOL_BRANCHES ["*"; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),13,29,44,102;
          ?(s:num->bool).
              (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
              (s:num->bool) HAS_SIZE (n:num) + 1 /\
              (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
              (f:num->real)
              (real_ge:real->real->bool)
              (s:num->bool) [104] by MIZ3_HOL_BRANCHES ["*"; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?s k:num. s SUBSET (1..m*n+1) /\\ s HAS_SIZE (n + 1) /\\\n              !i. i IN s ==> t(i) = k")
  MP_TAC),13,29,44,57,103;
          (?(s:num->bool).
               (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
               (s:num->bool) HAS_SIZE (m:num) + 1 /\
               (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
               (f:num->real)
               (real_le:real->real->bool)
               (s:num->bool)) \/
          (?(s:num->bool).
               (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
               (s:num->bool) HAS_SIZE (n:num) + 1 /\
               (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
               (f:num->real)
               (real_ge:real->real->bool)
               (s:num->bool)) [105]
            by MIZ3_HOL_BRANCHES ["*"; ""; ""] 1 (DISJ2_TAC),13,29,44,104;
        qed by MIZ3_HOL_BRANCHES ["*"; ""; ""] 1 (ALL_TAC),13,29,44,105;
        (?(s:num->bool).
             (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
             (s:num->bool) HAS_SIZE (m:num) + 1 /\
             (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
             (f:num->real)
             (real_le:real->real->bool)
             (s:num->bool)) \/
        (?(s:num->bool).
             (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
             (s:num->bool) HAS_SIZE (n:num) + 1 /\
             (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
             (f:num->real)
             (real_ge:real->real->bool)
             (s:num->bool)) [106] by MIZ3_HOL_BRANCHES ["*"; ""] 2 (SUBGOAL_THEN (parse_term "!i. i IN (1..m*n+1) ==> 1 <= t i /\\ t i <= m")
  ASSUME_TAC),13,29,42,43;
      qed by MIZ3_HOL_BRANCHES ["*"; ""] 1 (ALL_TAC),13,29,106;
    qed
      by MIZ3_HOL_BRANCHES ["*"] 2 (ASM_CASES_TAC (parse_term "?i. i IN (1..m*n+1) /\\ m + 1 <= t(i)")),13,14,28;
    (?(k:num->num).
         !(i:num).
             (i:num) IN 1..(m:num) * (n:num) + 1
             ==> (?(s:num->bool).
                      (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                      (s:num->bool) HAS_SIZE (k:num->num) (i:num) /\
                      (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                      (f:num->real)
                      (real_le:real->real->bool)
                      (s:num->bool) /\
                      (i:num) IN (s:num->bool) /\
                      (!(j:num).
                           (j:num) IN (s:num->bool)
                           ==> (i:num) <= (j:num))) /\
                 (!(l:num).
                      (?(s:num->bool).
                           (s:num->bool) SUBSET
                           1..(m:num) * (n:num) + 1 /\
                           (s:num->bool) HAS_SIZE (l:num) /\
                           (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                           (f:num->real)
                           (real_le:real->real->bool)
                           (s:num->bool) /\
                           (i:num) IN (s:num->bool) /\
                           (!(j:num).
                                (j:num) IN (s:num->bool)
                                ==> (i:num) <= (j:num)))
                      ==> (l:num) <= (k:num->num) (i:num)))
    ==> (?(s:num->bool).
             (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
             (s:num->bool) HAS_SIZE (m:num) + 1 /\
             (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
             (f:num->real)
             (real_le:real->real->bool)
             (s:num->bool)) \/
        (?(s:num->bool).
             (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
             (s:num->bool) HAS_SIZE (n:num) + 1 /\
             (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
             (f:num->real)
             (real_ge:real->real->bool)
             (s:num->bool)) [107]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "t:num->num") (LABEL_TAC "*"))),12;
    (!(i:num).
         (i:num) IN 1..(m:num) * (n:num) + 1
         ==> (?(k:num).
                  (?(s:num->bool).
                       (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
                       (s:num->bool) HAS_SIZE (k:num) /\
                       (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                       (f:num->real)
                       (real_le:real->real->bool)
                       (s:num->bool) /\
                       (i:num) IN (s:num->bool) /\
                       (!(j:num).
                            (j:num) IN (s:num->bool)
                            ==> (i:num) <= (j:num))) /\
                  (!(l:num).
                       (?(s:num->bool).
                            (s:num->bool) SUBSET
                            1..(m:num) * (n:num) + 1 /\
                            (s:num->bool) HAS_SIZE (l:num) /\
                            (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
                            (f:num->real)
                            (real_le:real->real->bool)
                            (s:num->bool) /\
                            (i:num) IN (s:num->bool) /\
                            (!(j:num).
                                 (j:num) IN (s:num->bool)
                                 ==> (i:num) <= (j:num)))
                       ==> (l:num) <= (k:num))))
    ==> (?(s:num->bool).
             (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
             (s:num->bool) HAS_SIZE (m:num) + 1 /\
             (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
             (f:num->real)
             (real_le:real->real->bool)
             (s:num->bool)) \/
        (?(s:num->bool).
             (s:num->bool) SUBSET 1..(m:num) * (n:num) + 1 /\
             (s:num->bool) HAS_SIZE (n:num) + 1 /\
             (mono_on:(num->real)->(real->real->bool)->(num->bool)->bool)
             (f:num->real)
             (real_ge:real->real->bool)
             (s:num->bool)) [108]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_IMP_EXISTS_THM; SKOLEM_THM]),107;
  qed by MIZ3_HOL_BRANCHES [] 2 (SUBGOAL_THEN
  (parse_term
     "!i. i IN (1..m*n+1)\n        ==> ?k. (?s. s SUBSET (1..m*n+1) /\\ s HAS_SIZE k /\\\n                     mono_on f (<=) s /\\ i IN s /\\ (!j. j IN s ==> i <= j)) /\\\n                (!l. (?s. s SUBSET (1..m*n+1) /\\ s HAS_SIZE l /\\\n                     mono_on f (<=) s /\\ i IN s /\\ (!j. j IN s ==> i <= j))\n                     ==> l <= k)")
  MP_TAC),3,108;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

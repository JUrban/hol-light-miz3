(* ========================================================================= *)
(* Inclusion-exclusion principle, the usual and generalized forms.           *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Simple set theory lemmas.                                                 *)
(* ------------------------------------------------------------------------- *)

let SUBSET_INSERT_EXISTS = Miz3_inline.prove
 (`!s x:A t. s SUBSET (x INSERT t) <=>
                s SUBSET t \/ ?u. u SUBSET t /\ s = x INSERT u`,
  ("@binding:100/inclusion_exclusion.ml:9:4:SUBSET_INSERT_EXISTS:0", {miz|!(s:A->bool) (x:A) (t:A->bool).
    ((s:A->bool) SUBSET (x:A) INSERT (t:A->bool)) =
    ((s:A->bool) SUBSET (t:A->bool) \/
     (?(u:A->bool).
          (u:A->bool) SUBSET (t:A->bool) /\
          (s:A->bool) = (x:A) INSERT (u:A->bool))) [1]
proof
  !(t:A->bool) (s:A->bool) (x:A).
      ((s:A->bool) SUBSET (x:A) INSERT (t:A->bool)) =
      ((s:A->bool) SUBSET (t:A->bool) \/
       (?(u:A->bool).
            (u:A->bool) SUBSET (t:A->bool) /\
            (s:A->bool) = (x:A) INSERT (u:A->bool))) [2]
  proof
    let t s be A->bool;
    let x be A;
    (s:A->bool) SUBSET (x:A) INSERT (t:A->bool) /\
    ~((s:A->bool) SUBSET (t:A->bool))
    ==> (?(u:A->bool).
             (u:A->bool) SUBSET (t:A->bool) /\
             (s:A->bool) = (x:A) INSERT (u:A->bool)) [3]
    proof
      assume (s:A->bool) SUBSET (x:A) INSERT (t:A->bool) /\
             ~((s:A->bool) SUBSET (t:A->bool)) [4];
      (s:A->bool) DELETE (x:A) SUBSET (t:A->bool) /\
      (s:A->bool) = (x:A) INSERT ((s:A->bool) DELETE (x:A)) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM SET_TAC []),4;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "s DELETE (x:A)")),4,5;
    (s:A->bool) SUBSET (x:A) INSERT (t:A->bool)
    ==> (s:A->bool) SUBSET (t:A->bool) \/
        (?(u:A->bool).
             (u:A->bool) SUBSET (t:A->bool) /\
             (s:A->bool) = (x:A) INSERT (u:A->bool)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (TAUT (parse_term "(a /\\ ~b ==> c) ==> a ==> b \\/ c"))),3;
    (s:A->bool) SUBSET (t:A->bool) \/
    (?(u:A->bool).
         (u:A->bool) SUBSET (t:A->bool) /\
         (s:A->bool) = (x:A) INSERT (u:A->bool))
    ==> (s:A->bool) SUBSET (x:A) INSERT (t:A->bool) [7] by SET_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),6,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let FINITE_SUBSETS_RESTRICT = Miz3_inline.prove
 (`!s:A->bool p. FINITE s ==> FINITE {t | t SUBSET s /\ p t}`,
  ("@binding:100/inclusion_exclusion.ml:16:4:FINITE_SUBSETS_RESTRICT:0", {miz|!(s:A->bool) (p:(A->bool)->bool).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (FINITE:((A->bool)->bool)->bool)
        {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                       (p:(A->bool)->bool) (t:A->bool)} [1]
proof
  let s be A->bool;
  let p be (A->bool)->bool;
  assume (FINITE:(A->bool)->bool) (s:A->bool) [2];
  {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                 (p:(A->bool)->bool) (t:A->bool)} SUBSET
  {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool)} [3]
    by MIZ3_HOL_CONTEXT [""] (SET_TAC []),2;
  ((((/\) :bool->bool->bool)
    ((FINITE :((A->bool)->bool)->bool)
     ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
      (\(v :A->bool).
       (((?) :((A->bool)->bool)->bool)
        (\(t :A->bool).
         ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
           ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
            (s :A->bool))) (t :A->bool))))))))
   ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
     ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
      (\(v :A->bool).
       (((?) :((A->bool)->bool)->bool)
        (\(t :A->bool).
         ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
           ((((/\) :bool->bool->bool)
             ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
              (s :A->bool))) ((p :(A->bool)->bool) (t :A->bool))))
          (t :A->bool)))))))
    ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
     (\(v :A->bool).
      (((?) :((A->bool)->bool)->bool)
       (\(t :A->bool).
        ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
          ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
           (s :A->bool))) (t :A->bool)))))))) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [FINITE_POWERSET]),2,3;
  ?(t:(A->bool)->bool).
      (FINITE:((A->bool)->bool)->bool) (t:(A->bool)->bool) /\
      {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                     (p:(A->bool)->bool) (t:A->bool)} SUBSET
      (t:(A->bool)->bool) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "{t:A->bool | t SUBSET s}")),2,4;
qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_SUBSET),2,5;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Versions for additive real functions, where the additivity applies only   *)
(* to some specific subsets (e.g. cardinality of finite sets, measurable     *)
(* sets with bounded measure).                                               *)
(* ------------------------------------------------------------------------- *)

let INCLUSION_EXCLUSION_REAL_RESTRICTED_INDEXED = Miz3_inline.prove
 (`!P (f:(A->bool)->real) (A:I->bool) (x:I->(A->bool)).
        (!s t. P s /\ P t /\ DISJOINT s t
               ==> f(s UNION t) = f(s) + f(t)) /\
        P {} /\
        (!s t. P s /\ P t ==> P(s INTER t) /\ P(s UNION t) /\ P(s DIFF t)) /\
        FINITE A /\ (!a. a IN A ==> P(x a))
        ==> f(UNIONS(IMAGE x A)) =
            sum {B | B SUBSET A /\ ~(B = {})}
                (\B. (-- &1) pow (CARD B + 1) * f(INTERS(IMAGE x B)))`,
  ("@binding:100/inclusion_exclusion.ml:28:4:INCLUSION_EXCLUSION_REAL_RESTRICTED_INDEXED:0", {miz|!(P:(A->bool)->bool) (f:(A->bool)->real) 
    (A:I->bool) (x:I->A->bool).
    (!(s:A->bool) (t:A->bool).
         (P:(A->bool)->bool) (s:A->bool) /\
         (P:(A->bool)->bool) (t:A->bool) /\
         (DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool) (t:A->bool)
         ==> (f:(A->bool)->real) ((s:A->bool) UNION (t:A->bool)) =
             (real_add:real->real->real)
             ((f:(A->bool)->real) (s:A->bool))
             ((f:(A->bool)->real) (t:A->bool))) /\
    (P:(A->bool)->bool) {} /\
    (!(s:A->bool) (t:A->bool).
         (P:(A->bool)->bool) (s:A->bool) /\
         (P:(A->bool)->bool) (t:A->bool)
         ==> (P:(A->bool)->bool) ((s:A->bool) INTER (t:A->bool)) /\
             (P:(A->bool)->bool) ((s:A->bool) UNION (t:A->bool)) /\
             (P:(A->bool)->bool) ((s:A->bool) DIFF (t:A->bool))) /\
    (FINITE:(I->bool)->bool) (A:I->bool) /\
    (!(a:I).
         (a:I) IN (A:I->bool)
         ==> (P:(A->bool)->bool) ((x:I->A->bool) (a:I)))
    ==> (f:(A->bool)->real)
        ((UNIONS:((A->bool)->bool)->A->bool)
        ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
         (x:I->A->bool)
        (A:I->bool))) =
        (sum:((I->bool)->bool)->((I->bool)->real)->real)
        {(B:I->bool) | (B:I->bool) SUBSET (A:I->bool) /\
                       ~((B:I->bool) = {})}
        (\(B:I->bool).
             (real_mul:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             ((CARD:(I->bool)->num) (B:I->bool) + 1))
             ((f:(A->bool)->real)
             ((INTERS:((A->bool)->bool)->A->bool)
             ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
              (x:I->A->bool)
             (B:I->bool))))) [1]
proof
  !(P:(A->bool)->bool) (f:(A->bool)->real).
      (!(s:A->bool).
           (P:(A->bool)->bool) (s:A->bool)
           ==> (!(t:A->bool).
                    (P:(A->bool)->bool) (t:A->bool)
                    ==> (DISJOINT:(A->bool)->(A->bool)->bool)
                        (s:A->bool)
                        (t:A->bool)
                    ==> (f:(A->bool)->real)
                        ((s:A->bool) UNION (t:A->bool)) =
                        (real_add:real->real->real)
                        ((f:(A->bool)->real) (s:A->bool))
                        ((f:(A->bool)->real) (t:A->bool))))
      ==> (P:(A->bool)->bool) {}
      ==> (!(s:A->bool).
               (P:(A->bool)->bool) (s:A->bool)
               ==> (!(t:A->bool).
                        (P:(A->bool)->bool) (t:A->bool)
                        ==> (P:(A->bool)->bool)
                            ((s:A->bool) INTER (t:A->bool)) /\
                            (P:(A->bool)->bool)
                            ((s:A->bool) UNION (t:A->bool)) /\
                            (P:(A->bool)->bool)
                            ((s:A->bool) DIFF (t:A->bool))))
      ==> (!(A:I->bool).
               (FINITE:(I->bool)->bool) (A:I->bool)
               ==> (!(x:I->A->bool).
                        (!(a:I).
                             (a:I) IN (A:I->bool)
                             ==> (P:(A->bool)->bool)
                                 ((x:I->A->bool) (a:I)))
                        ==> (f:(A->bool)->real)
                            ((UNIONS:((A->bool)->bool)->A->bool)
                            ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x:I->A->bool)
                            (A:I->bool))) =
                            (sum:((I->bool)->bool)->((I->bool)->real)->real)
                            {(B:I->bool) | 
                            (B:I->bool) SUBSET (A:I->bool) /\
                            ~((B:I->bool) = {})}
                            (\(B:I->bool).
                                 (real_mul:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_neg:real->real)
                                  ((real_of_num:num->real)1))
                                 ((CARD:(I->bool)->num) (B:I->bool) +
                                  1))
                                 ((f:(A->bool)->real)
                                 ((INTERS:((A->bool)->bool)->A->bool)
                                 ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                                  (x:I->A->bool)
                                 (B:I->bool))))))) [2]
  proof
    let P be (A->bool)->bool;
    let f be (A->bool)->real;
    (!(s:A->bool) (t:A->bool).
         (P:(A->bool)->bool) (s:A->bool) /\
         (P:(A->bool)->bool) (t:A->bool)
         ==> (P:(A->bool)->bool) ((s:A->bool) INTER (t:A->bool)) /\
             (P:(A->bool)->bool) ((s:A->bool) UNION (t:A->bool)) /\
             (P:(A->bool)->bool) ((s:A->bool) DIFF (t:A->bool)))
    ==> (P:(A->bool)->bool) {}
    ==> (!(s:A->bool) (t:A->bool).
             (P:(A->bool)->bool) (s:A->bool) /\
             (P:(A->bool)->bool) (t:A->bool) /\
             (DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool)
             (t:A->bool)
             ==> (f:(A->bool)->real) ((s:A->bool) UNION (t:A->bool)) =
                 (real_add:real->real->real)
                 ((f:(A->bool)->real) (s:A->bool))
                 ((f:(A->bool)->real) (t:A->bool)))
    ==> (!(A:I->bool).
             (FINITE:(I->bool)->bool) (A:I->bool)
             ==> (!(x:I->A->bool).
                      (!(a:I).
                           (a:I) IN (A:I->bool)
                           ==> (P:(A->bool)->bool)
                               ((x:I->A->bool) (a:I)))
                      ==> (f:(A->bool)->real)
                          ((UNIONS:((A->bool)->bool)->A->bool)
                          ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                           (x:I->A->bool)
                          (A:I->bool))) =
                          (sum:((I->bool)->bool)->((I->bool)->real)->real)
                          {(B:I->bool) | 
                          (B:I->bool) SUBSET (A:I->bool) /\
                          ~((B:I->bool) = {})}
                          (\(B:I->bool).
                               (real_mul:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_neg:real->real)
                                ((real_of_num:num->real)1))
                               ((CARD:(I->bool)->num) (B:I->bool) + 1))
                               ((f:(A->bool)->real)
                               ((INTERS:((A->bool)->bool)->A->bool)
                               ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                                (x:I->A->bool)
                               (B:I->bool))))))) [3]
    proof
      assume !(s:A->bool) (t:A->bool).
                 (P:(A->bool)->bool) (s:A->bool) /\
                 (P:(A->bool)->bool) (t:A->bool)
                 ==> (P:(A->bool)->bool)
                     ((s:A->bool) INTER (t:A->bool)) /\
                     (P:(A->bool)->bool)
                     ((s:A->bool) UNION (t:A->bool)) /\
                     (P:(A->bool)->bool) ((s:A->bool) DIFF (t:A->bool)) [4];
      assume (P:(A->bool)->bool) {} [5];
      assume !(s:A->bool) (t:A->bool).
                 (P:(A->bool)->bool) (s:A->bool) /\
                 (P:(A->bool)->bool) (t:A->bool) /\
                 (DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool)
                 (t:A->bool)
                 ==> (f:(A->bool)->real)
                     ((s:A->bool) UNION (t:A->bool)) =
                     (real_add:real->real->real)
                     ((f:(A->bool)->real) (s:A->bool))
                     ((f:(A->bool)->real) (t:A->bool)) [6];
      !(A:I->bool).
          (A:I->bool) = {}
          ==> (!(x:I->A->bool).
                   (!(a:I).
                        (a:I) IN (A:I->bool)
                        ==> (P:(A->bool)->bool) ((x:I->A->bool) (a:I)))
                   ==> (f:(A->bool)->real)
                       ((UNIONS:((A->bool)->bool)->A->bool)
                       ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                        (x:I->A->bool)
                       (A:I->bool))) =
                       (sum:((I->bool)->bool)->((I->bool)->real)->real)
                       {(B:I->bool) | (B:I->bool) SUBSET (A:I->bool) /\
                                      ~((B:I->bool) = {})}
                       (\(B:I->bool).
                            (real_mul:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_neg:real->real)
                             ((real_of_num:num->real)1))
                            ((CARD:(I->bool)->num) (B:I->bool) + 1))
                            ((f:(A->bool)->real)
                            ((INTERS:((A->bool)->bool)->A->bool)
                            ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x:I->A->bool)
                            (B:I->bool)))))) [7]
      proof
        let A be I->bool;
        !(x:I->A->bool).
            (!(a:I).
                 (a:I) IN {}
                 ==> (P:(A->bool)->bool) ((x:I->A->bool) (a:I)))
            ==> (f:(A->bool)->real) {} = (real_of_num:num->real)0 [8]
        proof
          let x be I->A->bool;
          assume !(a:I).
                     (a:I) IN {}
                     ==> (P:(A->bool)->bool) ((x:I->A->bool) (a:I)) [9];
          (f:(A->bool)->real) {} =
          (real_add:real->real->real) ((f:(A->bool)->real) {})
          ((f:(A->bool)->real) {})
          ==> (P:(A->bool)->bool) ({} INTER {}) /\
              (P:(A->bool)->bool) ({} DIFF {})
          ==> (f:(A->bool)->real) {} = (real_of_num:num->real)0 [10]
            by MIZ3_HOL_CONTEXT [""; ""] (REAL_ARITH_TAC),5,9;
          ((P:(A->bool)->bool) {} /\
           (P:(A->bool)->bool) {} /\
           (DISJOINT:(A->bool)->(A->bool)->bool) {} {}
           ==> (f:(A->bool)->real) ({} UNION {}) =
               (real_add:real->real->real) ((f:(A->bool)->real) {})
               ((f:(A->bool)->real) {}))
          ==> ((P:(A->bool)->bool) {} /\ (P:(A->bool)->bool) {}
               ==> (P:(A->bool)->bool) ({} INTER {}) /\
                   (P:(A->bool)->bool) ({} UNION {}) /\
                   (P:(A->bool)->bool) ({} DIFF {}))
          ==> (f:(A->bool)->real) {} = (real_of_num:num->real)0 [11]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [UNION_EMPTY; DISJOINT_EMPTY]),5,9,10;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT
  (FIRST_X_ASSUM
     ((o) MP_TAC (SPECL [parse_term "{}:A->bool"; parse_term "{}:A->bool"])))),6,5,4,9,11;
        !(x:I->A->bool).
            (!(a:I).
                 (a:I) IN {}
                 ==> (P:(A->bool)->bool) ((x:I->A->bool) (a:I)))
            ==> (f:(A->bool)->real) {} =
                (sum:((I->bool)->bool)->((I->bool)->real)->real)
                {(B:I->bool) | (F:bool)}
                (\(B:I->bool).
                     (real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_neg:real->real)
                      ((real_of_num:num->real)1))
                     ((CARD:(I->bool)->num) (B:I->bool) + 1))
                     ((f:(A->bool)->real)
                     ((INTERS:((A->bool)->bool)->A->bool)
                     ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                      (x:I->A->bool)
                     (B:I->bool))))) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [EMPTY_GSPEC; SUM_CLAUSES]),6,5,4,8;
        !(x:I->A->bool).
            (!(a:I).
                 (a:I) IN {}
                 ==> (P:(A->bool)->bool) ((x:I->A->bool) (a:I)))
            ==> (f:(A->bool)->real)
                ((UNIONS:((A->bool)->bool)->A->bool)
                ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                 (x:I->A->bool)
                {})) =
                (sum:((I->bool)->bool)->((I->bool)->real)->real)
                {(B:I->bool) | (B:I->bool) SUBSET {} /\
                               ~((B:I->bool) = {})}
                (\(B:I->bool).
                     (real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_neg:real->real)
                      ((real_of_num:num->real)1))
                     ((CARD:(I->bool)->num) (B:I->bool) + 1))
                     ((f:(A->bool)->real)
                     ((INTERS:((A->bool)->bool)->A->bool)
                     ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                      (x:I->A->bool)
                     (B:I->bool))))) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [UNIONS_0; IMAGE_CLAUSES; SUBSET_EMPTY; TAUT (parse_term "~(p /\\ ~p)")]),6,5,4,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),6,5,4,13;
      ((((==>) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(m :num).
          ((((==>) :bool->bool->bool)
            ((((<) :num->num->bool) (m :num))
             ((NUMERAL :num->num) (_0 :num))))
           (((!) :((I->bool)->bool)->bool)
            (\(A :I->bool).
             ((((==>) :bool->bool->bool)
               ((((HAS_SIZE) :(I->bool)->num->bool) (A :I->bool))
                (m :num)))
              (((!) :((I->A->bool)->bool)->bool)
               (\(x :I->A->bool).
                ((((==>) :bool->bool->bool)
                  (((!) :(I->bool)->bool)
                   (\(a :I).
                    ((((==>) :bool->bool->bool)
                      ((((IN) :I->(I->bool)->bool) (a :I))
                       (A :I->bool)))
                     ((P :(A->bool)->bool) ((x :I->A->bool) (a :I)))))))
                 ((((=) :real->real->bool)
                   ((f :(A->bool)->real)
                    ((UNIONS :((A->bool)->bool)->A->bool)
                     (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                       (x :I->A->bool)) (A :I->bool)))))
                  (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                    ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                     (\(v :I->bool).
                      (((?) :((I->bool)->bool)->bool)
                       (\(B :I->bool).
                        ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                           (v :I->bool))
                          ((((/\) :bool->bool->bool)
                            ((((SUBSET) :(I->bool)->(I->bool)->bool)
                              (B :I->bool)) (A :I->bool)))
                           (((~) :bool->bool)
                            ((((=) :(I->bool)->(I->bool)->bool)
                              (B :I->bool)) (EMPTY :I->bool)))))
                         (B :I->bool)))))))
                   (\(B :I->bool).
                    (((real_mul :real->real->real)
                      (((real_pow :real->num->real)
                        ((real_neg :real->real)
                         ((real_of_num :num->real)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))))
                       ((((+) :num->num->num)
                         ((CARD :(I->bool)->num) (B :I->bool)))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))))
                     ((f :(A->bool)->real)
                      ((INTERS :((A->bool)->bool)->A->bool)
                       (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                         (x :I->A->bool)) (B :I->bool))))))))))))))))))
       (((!) :((I->bool)->bool)->bool)
        (\(A :I->bool).
         ((((==>) :bool->bool->bool)
           ((((=) :(I->bool)->(I->bool)->bool) (A :I->bool))
            (EMPTY :I->bool)))
          (((!) :((I->A->bool)->bool)->bool)
           (\(x :I->A->bool).
            ((((==>) :bool->bool->bool)
              (((!) :(I->bool)->bool)
               (\(a :I).
                ((((==>) :bool->bool->bool)
                  ((((IN) :I->(I->bool)->bool) (a :I)) (A :I->bool)))
                 ((P :(A->bool)->bool) ((x :I->A->bool) (a :I)))))))
             ((((=) :real->real->bool)
               ((f :(A->bool)->real)
                ((UNIONS :((A->bool)->bool)->A->bool)
                 (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                   (x :I->A->bool)) (A :I->bool)))))
              (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                 (\(v :I->bool).
                  (((?) :((I->bool)->bool)->bool)
                   (\(B :I->bool).
                    ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                       (v :I->bool))
                      ((((/\) :bool->bool->bool)
                        ((((SUBSET) :(I->bool)->(I->bool)->bool)
                          (B :I->bool)) (A :I->bool)))
                       (((~) :bool->bool)
                        ((((=) :(I->bool)->(I->bool)->bool)
                          (B :I->bool)) (EMPTY :I->bool)))))
                     (B :I->bool)))))))
               (\(B :I->bool).
                (((real_mul :real->real->real)
                  (((real_pow :real->num->real)
                    ((real_neg :real->real)
                     ((real_of_num :num->real)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((+) :num->num->num)
                     ((CARD :(I->bool)->num) (B :I->bool)))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((f :(A->bool)->real)
                  ((INTERS :((A->bool)->bool)->A->bool)
                   (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                     (x :I->A->bool)) (B :I->bool))))))))))))))) [14]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),6,5,4,7;
      (((!) :(num->bool)->bool)
       (\(n :num).
        ((((==>) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            (((!) :(num->bool)->bool)
             (\(m :num).
              ((((==>) :bool->bool->bool)
                ((((<) :num->num->bool) (m :num)) (n :num)))
               (((!) :((I->bool)->bool)->bool)
                (\(A :I->bool).
                 ((((==>) :bool->bool->bool)
                   ((((HAS_SIZE) :(I->bool)->num->bool) (A :I->bool))
                    (m :num)))
                  (((!) :((I->A->bool)->bool)->bool)
                   (\(x :I->A->bool).
                    ((((==>) :bool->bool->bool)
                      (((!) :(I->bool)->bool)
                       (\(a :I).
                        ((((==>) :bool->bool->bool)
                          ((((IN) :I->(I->bool)->bool) (a :I))
                           (A :I->bool)))
                         ((P :(A->bool)->bool)
                          ((x :I->A->bool) (a :I)))))))
                     ((((=) :real->real->bool)
                       ((f :(A->bool)->real)
                        ((UNIONS :((A->bool)->bool)->A->bool)
                         (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                           (x :I->A->bool)) (A :I->bool)))))
                      (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                        ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                         (\(v :I->bool).
                          (((?) :((I->bool)->bool)->bool)
                           (\(B :I->bool).
                            ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                               (v :I->bool))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (A :I->bool)))
                               (((~) :bool->bool)
                                ((((=) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (EMPTY :I->bool)))))
                             (B :I->bool)))))))
                       (\(B :I->bool).
                        (((real_mul :real->real->real)
                          (((real_pow :real->num->real)
                            ((real_neg :real->real)
                             ((real_of_num :num->real)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((((+) :num->num->num)
                             ((CARD :(I->bool)->num) (B :I->bool)))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((f :(A->bool)->real)
                          ((INTERS :((A->bool)->bool)->A->bool)
                           (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x :I->A->bool)) (B :I->bool))))))))))))))))))
           (((!) :((I->bool)->bool)->bool)
            (\(A :I->bool).
             ((((==>) :bool->bool->bool)
               ((((HAS_SIZE) :(I->bool)->num->bool) (A :I->bool))
                (n :num)))
              (((!) :((I->A->bool)->bool)->bool)
               (\(x :I->A->bool).
                ((((==>) :bool->bool->bool)
                  (((!) :(I->bool)->bool)
                   (\(a :I).
                    ((((==>) :bool->bool->bool)
                      ((((IN) :I->(I->bool)->bool) (a :I))
                       (A :I->bool)))
                     ((P :(A->bool)->bool) ((x :I->A->bool) (a :I)))))))
                 ((((=) :real->real->bool)
                   ((f :(A->bool)->real)
                    ((UNIONS :((A->bool)->bool)->A->bool)
                     (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                       (x :I->A->bool)) (A :I->bool)))))
                  (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                    ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                     (\(v :I->bool).
                      (((?) :((I->bool)->bool)->bool)
                       (\(B :I->bool).
                        ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                           (v :I->bool))
                          ((((/\) :bool->bool->bool)
                            ((((SUBSET) :(I->bool)->(I->bool)->bool)
                              (B :I->bool)) (A :I->bool)))
                           (((~) :bool->bool)
                            ((((=) :(I->bool)->(I->bool)->bool)
                              (B :I->bool)) (EMPTY :I->bool)))))
                         (B :I->bool)))))))
                   (\(B :I->bool).
                    (((real_mul :real->real->real)
                      (((real_pow :real->num->real)
                        ((real_neg :real->real)
                         ((real_of_num :num->real)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))))
                       ((((+) :num->num->num)
                         ((CARD :(I->bool)->num) (B :I->bool)))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))))
                     ((f :(A->bool)->real)
                      ((INTERS :((A->bool)->bool)->A->bool)
                       (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                         (x :I->A->bool)) (B :I->bool))))))))))))))))
         ((((==>) :bool->bool->bool)
           (((!) :(num->bool)->bool)
            (\(m :num).
             ((((==>) :bool->bool->bool)
               ((((<) :num->num->bool) (m :num))
                ((SUC :num->num) (n :num))))
              (((!) :((I->bool)->bool)->bool)
               (\(A :I->bool).
                ((((==>) :bool->bool->bool)
                  ((((HAS_SIZE) :(I->bool)->num->bool) (A :I->bool))
                   (m :num)))
                 (((!) :((I->A->bool)->bool)->bool)
                  (\(x :I->A->bool).
                   ((((==>) :bool->bool->bool)
                     (((!) :(I->bool)->bool)
                      (\(a :I).
                       ((((==>) :bool->bool->bool)
                         ((((IN) :I->(I->bool)->bool) (a :I))
                          (A :I->bool)))
                        ((P :(A->bool)->bool) ((x :I->A->bool) (a :I)))))))
                    ((((=) :real->real->bool)
                      ((f :(A->bool)->real)
                       ((UNIONS :((A->bool)->bool)->A->bool)
                        (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                          (x :I->A->bool)) (A :I->bool)))))
                     (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                       ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                        (\(v :I->bool).
                         (((?) :((I->bool)->bool)->bool)
                          (\(B :I->bool).
                           ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                              (v :I->bool))
                             ((((/\) :bool->bool->bool)
                               ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                 (B :I->bool)) (A :I->bool)))
                              (((~) :bool->bool)
                               ((((=) :(I->bool)->(I->bool)->bool)
                                 (B :I->bool)) (EMPTY :I->bool)))))
                            (B :I->bool)))))))
                      (\(B :I->bool).
                       (((real_mul :real->real->real)
                         (((real_pow :real->num->real)
                           ((real_neg :real->real)
                            ((real_of_num :num->real)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((((+) :num->num->num)
                            ((CARD :(I->bool)->num) (B :I->bool)))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((f :(A->bool)->real)
                         ((INTERS :((A->bool)->bool)->A->bool)
                          (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                            (x :I->A->bool)) (B :I->bool))))))))))))))))))
          (((!) :((I->bool)->bool)->bool)
           (\(A :I->bool).
            (((!) :(I->bool)->bool)
             (\(a :I).
              (((!) :((I->bool)->bool)->bool)
               (\(t :I->bool).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((HAS_SIZE) :(I->bool)->num->bool) (t :I->bool))
                     (n :num)))
                   ((((/\) :bool->bool->bool)
                     (((~) :bool->bool)
                      ((((IN) :I->(I->bool)->bool) (a :I))
                       (t :I->bool))))
                    ((((=) :(I->bool)->(I->bool)->bool) (A :I->bool))
                     ((((INSERT) :I->(I->bool)->I->bool) (a :I))
                      (t :I->bool))))))
                 (((!) :((I->A->bool)->bool)->bool)
                  (\(x :I->A->bool).
                   ((((==>) :bool->bool->bool)
                     (((!) :(I->bool)->bool)
                      (\(a :I).
                       ((((==>) :bool->bool->bool)
                         ((((IN) :I->(I->bool)->bool) (a :I))
                          (A :I->bool)))
                        ((P :(A->bool)->bool) ((x :I->A->bool) (a :I)))))))
                    ((((=) :real->real->bool)
                      ((f :(A->bool)->real)
                       ((UNIONS :((A->bool)->bool)->A->bool)
                        (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                          (x :I->A->bool)) (A :I->bool)))))
                     (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                       ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                        (\(v :I->bool).
                         (((?) :((I->bool)->bool)->bool)
                          (\(B :I->bool).
                           ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                              (v :I->bool))
                             ((((/\) :bool->bool->bool)
                               ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                 (B :I->bool)) (A :I->bool)))
                              (((~) :bool->bool)
                               ((((=) :(I->bool)->(I->bool)->bool)
                                 (B :I->bool)) (EMPTY :I->bool)))))
                            (B :I->bool)))))))
                      (\(B :I->bool).
                       (((real_mul :real->real->real)
                         (((real_pow :real->num->real)
                           ((real_neg :real->real)
                            ((real_of_num :num->real)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((((+) :num->num->num)
                            ((CARD :(I->bool)->num) (B :I->bool)))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((f :(A->bool)->real)
                         ((INTERS :((A->bool)->bool)->A->bool)
                          (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                            (x :I->A->bool)) (B :I->bool)))))))))))))))))))))) [15]
      proof
        let n be num;
        ((((==>) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(m :num).
            ((((==>) :bool->bool->bool)
              ((((<) :num->num->bool) (m :num))
               ((SUC :num->num) (n :num))))
             (((!) :((I->bool)->bool)->bool)
              (\(A :I->bool).
               ((((==>) :bool->bool->bool)
                 ((((HAS_SIZE) :(I->bool)->num->bool) (A :I->bool))
                  (m :num)))
                (((!) :((I->A->bool)->bool)->bool)
                 (\(x :I->A->bool).
                  ((((==>) :bool->bool->bool)
                    (((!) :(I->bool)->bool)
                     (\(a :I).
                      ((((==>) :bool->bool->bool)
                        ((((IN) :I->(I->bool)->bool) (a :I))
                         (A :I->bool)))
                       ((P :(A->bool)->bool) ((x :I->A->bool) (a :I)))))))
                   ((((=) :real->real->bool)
                     ((f :(A->bool)->real)
                      ((UNIONS :((A->bool)->bool)->A->bool)
                       (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                         (x :I->A->bool)) (A :I->bool)))))
                    (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                      ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                       (\(v :I->bool).
                        (((?) :((I->bool)->bool)->bool)
                         (\(B :I->bool).
                          ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                             (v :I->bool))
                            ((((/\) :bool->bool->bool)
                              ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                (B :I->bool)) (A :I->bool)))
                             (((~) :bool->bool)
                              ((((=) :(I->bool)->(I->bool)->bool)
                                (B :I->bool)) (EMPTY :I->bool)))))
                           (B :I->bool)))))))
                     (\(B :I->bool).
                      (((real_mul :real->real->real)
                        (((real_pow :real->num->real)
                          ((real_neg :real->real)
                           ((real_of_num :num->real)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((((+) :num->num->num)
                           ((CARD :(I->bool)->num) (B :I->bool)))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))))
                       ((f :(A->bool)->real)
                        ((INTERS :((A->bool)->bool)->A->bool)
                         (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                           (x :I->A->bool)) (B :I->bool))))))))))))))))))
         (((!) :((I->bool)->bool)->bool)
          (\(A :I->bool).
           (((!) :(I->bool)->bool)
            (\(a :I).
             (((!) :((I->bool)->bool)->bool)
              (\(t :I->bool).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((HAS_SIZE) :(I->bool)->num->bool) (t :I->bool))
                    (n :num)))
                  ((((/\) :bool->bool->bool)
                    (((~) :bool->bool)
                     ((((IN) :I->(I->bool)->bool) (a :I)) (t :I->bool))))
                   ((((=) :(I->bool)->(I->bool)->bool) (A :I->bool))
                    ((((INSERT) :I->(I->bool)->I->bool) (a :I))
                     (t :I->bool))))))
                (((!) :((I->A->bool)->bool)->bool)
                 (\(x :I->A->bool).
                  ((((==>) :bool->bool->bool)
                    (((!) :(I->bool)->bool)
                     (\(a :I).
                      ((((==>) :bool->bool->bool)
                        ((((IN) :I->(I->bool)->bool) (a :I))
                         (A :I->bool)))
                       ((P :(A->bool)->bool) ((x :I->A->bool) (a :I)))))))
                   ((((=) :real->real->bool)
                     ((f :(A->bool)->real)
                      ((UNIONS :((A->bool)->bool)->A->bool)
                       (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                         (x :I->A->bool)) (A :I->bool)))))
                    (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                      ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                       (\(v :I->bool).
                        (((?) :((I->bool)->bool)->bool)
                         (\(B :I->bool).
                          ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                             (v :I->bool))
                            ((((/\) :bool->bool->bool)
                              ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                (B :I->bool)) (A :I->bool)))
                             (((~) :bool->bool)
                              ((((=) :(I->bool)->(I->bool)->bool)
                                (B :I->bool)) (EMPTY :I->bool)))))
                           (B :I->bool)))))))
                     (\(B :I->bool).
                      (((real_mul :real->real->real)
                        (((real_pow :real->num->real)
                          ((real_neg :real->real)
                           ((real_of_num :num->real)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((((+) :num->num->num)
                           ((CARD :(I->bool)->num) (B :I->bool)))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))))
                       ((f :(A->bool)->real)
                        ((INTERS :((A->bool)->bool)->A->bool)
                         (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                           (x :I->A->bool)) (B :I->bool))))))))))))))))))) [16]
        proof
          assume !(m:num).
                     (m:num) < (SUC:num->num) (n:num)
                     ==> (!(A:I->bool).
                              (A:I->bool) HAS_SIZE (m:num)
                              ==> (!(x:I->A->bool).
                                       (!(a:I).
                                            (a:I) IN (A:I->bool)
                                            ==> (P:(A->bool)->bool)
                                                ((x:I->A->bool) (a:I)))
                                       ==> (f:(A->bool)->real)
                                           ((UNIONS:((A->bool)->bool)->A->bool)
                                           ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                                            (x:I->A->bool)
                                           (A:I->bool))) =
                                           (sum:((I->bool)->bool)->((I->bool)->real)->real)
                                           {(B:I->bool) | 
                                           (B:I->bool) SUBSET
                                           (A:I->bool) /\
                                           ~((B:I->bool) = {})}
                                           (\(B:I->bool).
                                                (real_mul:real->real->real)
                                                ((real_pow:real->num->real)
                                                 ((real_neg:real->real)
                                                 ((real_of_num:num->real)1))
                                                ((CARD:(I->bool)->num)
                                                 (B:I->bool) +
                                                 1))
                                                ((f:(A->bool)->real)
                                                ((INTERS:((A->bool)->bool)->A->bool)
                                                ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                                                 (x:I->A->bool)
                                                (B:I->bool))))))) [17];
          !(a:I) (A:I->bool) (A0:I->bool).
              (A:I->bool) HAS_SIZE (n:num) /\
              ~((a:I) IN (A:I->bool)) /\
              (A0:I->bool) = (a:I) INSERT (A:I->bool)
              ==> (!(x:I->A->bool).
                       (!(a:I).
                            (a:I) IN (A0:I->bool)
                            ==> (P:(A->bool)->bool)
                                ((x:I->A->bool) (a:I)))
                       ==> (f:(A->bool)->real)
                           ((UNIONS:((A->bool)->bool)->A->bool)
                           ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                            (x:I->A->bool)
                           (A0:I->bool))) =
                           (sum:((I->bool)->bool)->((I->bool)->real)->real)
                           {(B:I->bool) | (B:I->bool) SUBSET
                                          (A0:I->bool) /\
                                          ~((B:I->bool) = {})}
                           (\(B:I->bool).
                                (real_mul:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_neg:real->real)
                                 ((real_of_num:num->real)1))
                                ((CARD:(I->bool)->num) (B:I->bool) + 1))
                                ((f:(A->bool)->real)
                                ((INTERS:((A->bool)->bool)->A->bool)
                                ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                                 (x:I->A->bool)
                                (B:I->bool)))))) [18]
          proof
            let a be I;
            let A A0 be I->bool;
            ~((a:I) IN (A:I->bool))
            ==> (A:I->bool) HAS_SIZE (n:num)
            ==> (A0:I->bool) = (a:I) INSERT (A:I->bool)
            ==> (!(x:I->A->bool).
                     (!(a:I).
                          (a:I) IN (A0:I->bool)
                          ==> (P:(A->bool)->bool)
                              ((x:I->A->bool) (a:I)))
                     ==> (f:(A->bool)->real)
                         ((UNIONS:((A->bool)->bool)->A->bool)
                         ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                          (x:I->A->bool)
                         (A0:I->bool))) =
                         (sum:((I->bool)->bool)->((I->bool)->real)->real)
                         {(B:I->bool) | (B:I->bool) SUBSET (A0:I->bool) /\
                                        ~((B:I->bool) = {})}
                         (\(B:I->bool).
                              (real_mul:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_neg:real->real)
                               ((real_of_num:num->real)1))
                              ((CARD:(I->bool)->num) (B:I->bool) + 1))
                              ((f:(A->bool)->real)
                              ((INTERS:((A->bool)->bool)->A->bool)
                              ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                               (x:I->A->bool)
                              (B:I->bool)))))) [19]
            proof
              assume ~((a:I) IN (A:I->bool)) [20];
              assume (A:I->bool) HAS_SIZE (n:num) [21];
              !(x:I->A->bool).
                  (!(a':I).
                       (a':I) IN (a:I) INSERT (A:I->bool)
                       ==> (P:(A->bool)->bool) ((x:I->A->bool) (a':I)))
                  ==> (f:(A->bool)->real)
                      ((UNIONS:((A->bool)->bool)->A->bool)
                      ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                       (x:I->A->bool)
                      ((a:I) INSERT (A:I->bool)))) =
                      (sum:((I->bool)->bool)->((I->bool)->real)->real)
                      {(B:I->bool) | (B:I->bool) SUBSET
                                     (a:I) INSERT (A:I->bool) /\
                                     ~((B:I->bool) = {})}
                      (\(B:I->bool).
                           (real_mul:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_neg:real->real)
                            ((real_of_num:num->real)1))
                           ((CARD:(I->bool)->num) (B:I->bool) + 1))
                           ((f:(A->bool)->real)
                           ((INTERS:((A->bool)->bool)->A->bool)
                           ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                            (x:I->A->bool)
                           (B:I->bool))))) [22]
              proof
                let x be I->A->bool;
                (!(a':I).
                     (a':I) IN (A:I->bool)
                     ==> (P:(A->bool)->bool) ((x:I->A->bool) (a':I)))
                ==> (P:(A->bool)->bool) ((x:I->A->bool) (a:I))
                ==> (f:(A->bool)->real)
                    ((UNIONS:((A->bool)->bool)->A->bool)
                    ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                     (x:I->A->bool)
                    ((a:I) INSERT (A:I->bool)))) =
                    (sum:((I->bool)->bool)->((I->bool)->real)->real)
                    {(B:I->bool) | (B:I->bool) SUBSET
                                   (a:I) INSERT (A:I->bool) /\
                                   ~((B:I->bool) = {})}
                    (\(B:I->bool).
                         (real_mul:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_neg:real->real)
                          ((real_of_num:num->real)1))
                         ((CARD:(I->bool)->num) (B:I->bool) + 1))
                         ((f:(A->bool)->real)
                         ((INTERS:((A->bool)->bool)->A->bool)
                         ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                          (x:I->A->bool)
                         (B:I->bool))))) [23]
                proof
                  assume !(a':I).
                             (a':I) IN (A:I->bool)
                             ==> (P:(A->bool)->bool)
                                 ((x:I->A->bool) (a':I)) [24];
                  assume (P:(A->bool)->bool) ((x:I->A->bool) (a:I)) [25];
                  (FINITE:(I->bool)->bool) (A:I->bool) [26]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [HAS_SIZE]),6,5,4,17,21,20,25;
                  ((!(b:I).
                        (b:I) IN {}
                        ==> (P:(A->bool)->bool) ((x:I->A->bool) (b:I)))
                   ==> (P:(A->bool)->bool)
                       ((UNIONS:((A->bool)->bool)->A->bool)
                       ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                        (x:I->A->bool)
                       {}))) /\
                  (!(x':I) (u:I->bool).
                       ((!(b:I).
                             (b:I) IN (u:I->bool)
                             ==> (P:(A->bool)->bool)
                                 ((x:I->A->bool) (b:I)))
                        ==> (P:(A->bool)->bool)
                            ((UNIONS:((A->bool)->bool)->A->bool)
                            ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x:I->A->bool)
                            (u:I->bool)))) /\
                       ~((x':I) IN (u:I->bool)) /\
                       (FINITE:(I->bool)->bool) (u:I->bool)
                       ==> (!(b:I).
                                (b:I) IN (x':I) INSERT (u:I->bool)
                                ==> (P:(A->bool)->bool)
                                    ((x:I->A->bool) (b:I)))
                       ==> (P:(A->bool)->bool)
                           ((UNIONS:((A->bool)->bool)->A->bool)
                           ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                            (x:I->A->bool)
                           ((x':I) INSERT (u:I->bool))))) [27]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [IMAGE_CLAUSES; UNIONS_0; UNIONS_INSERT; FORALL_IN_INSERT]),6,5,4,17,21,20,25;
                  !(u:I->bool).
                      (FINITE:(I->bool)->bool) (u:I->bool)
                      ==> (!(b:I).
                               (b:I) IN (u:I->bool)
                               ==> (P:(A->bool)->bool)
                                   ((x:I->A->bool) (b:I)))
                      ==> (P:(A->bool)->bool)
                          ((UNIONS:((A->bool)->bool)->A->bool)
                          ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                           (x:I->A->bool)
                          (u:I->bool))) [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),6,5,4,17,21,20,25,27;
                  (FINITE:(I->bool)->bool) (A:I->bool)
                  ==> (!(b:I).
                           (b:I) IN (A:I->bool)
                           ==> (P:(A->bool)->bool)
                               ((x:I->A->bool) (b:I)))
                  ==> (P:(A->bool)->bool)
                      ((UNIONS:((A->bool)->bool)->A->bool)
                      ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                       (x:I->A->bool)
                      (A:I->bool))) [29]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "A:I->bool"), (parse_term "u:I->bool"))),6,5,4,17,21,20,25,28;
                  (!(b:I).
                       (b:I) IN (A:I->bool)
                       ==> (P:(A->bool)->bool) ((x:I->A->bool) (b:I)))
                  ==> (P:(A->bool)->bool)
                      ((UNIONS:((A->bool)->bool)->A->bool)
                      ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                       (x:I->A->bool)
                      (A:I->bool))) [30]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE(A:I->bool)") MP_TAC),6,5,4,17,21,20,25,26,29;
                  (P:(A->bool)->bool)
                  ((UNIONS:((A->bool)->bool)->A->bool)
                  ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                   (x:I->A->bool)
                  (A:I->bool))) [31]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!b. b IN A ==> P((x:I->(A->bool)) b)")),6,5,4,17,21,20,25,24,30;
                  (P:(A->bool)->bool) ((x:I->A->bool) (a:I)) /\
                  (P:(A->bool)->bool)
                  ((UNIONS:((A->bool)->bool)->A->bool)
                  ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                   (x:I->A->bool)
                  (A:I->bool))) [32]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,17,21,20,25,24,31;
                  !(s:A->bool) (t:A->bool).
                      (P:(A->bool)->bool) (t:A->bool)
                      ==> (P:(A->bool)->bool) (s:A->bool)
                      ==> (f:(A->bool)->real)
                          ((s:A->bool) UNION (t:A->bool)) =
                          (real_sub:real->real->real)
                          ((real_add:real->real->real)
                           ((f:(A->bool)->real) (s:A->bool))
                          ((f:(A->bool)->real) (t:A->bool)))
                          ((f:(A->bool)->real)
                          ((s:A->bool) INTER (t:A->bool))) [33]
                  proof
                    let s t be A->bool;
                    assume (P:(A->bool)->bool) (t:A->bool) [34];
                    assume (P:(A->bool)->bool) (s:A->bool) [35];
                    (f:(A->bool)->real) (t:A->bool) =
                    (real_add:real->real->real)
                    ((f:(A->bool)->real)
                    ((s:A->bool) INTER (t:A->bool)))
                    ((f:(A->bool)->real)
                    ((t:A->bool) DIFF (s:A->bool)))
                    ==> (f:(A->bool)->real)
                        ((s:A->bool) UNION (t:A->bool)) =
                        (real_add:real->real->real)
                        ((f:(A->bool)->real) (s:A->bool))
                        ((f:(A->bool)->real)
                        ((t:A->bool) DIFF (s:A->bool)))
                    ==> (f:(A->bool)->real)
                        ((s:A->bool) UNION (t:A->bool)) =
                        (real_sub:real->real->real)
                        ((real_add:real->real->real)
                         ((f:(A->bool)->real) (s:A->bool))
                        ((f:(A->bool)->real) (t:A->bool)))
                        ((f:(A->bool)->real)
                        ((s:A->bool) INTER (t:A->bool))) [36]
                    proof
                      assume (f:(A->bool)->real) (t:A->bool) =
                             (real_add:real->real->real)
                             ((f:(A->bool)->real)
                             ((s:A->bool) INTER (t:A->bool)))
                             ((f:(A->bool)->real)
                             ((t:A->bool) DIFF (s:A->bool))) [37];
                      assume (f:(A->bool)->real)
                             ((s:A->bool) UNION (t:A->bool)) =
                             (real_add:real->real->real)
                             ((f:(A->bool)->real) (s:A->bool))
                             ((f:(A->bool)->real)
                             ((t:A->bool) DIFF (s:A->bool))) [38];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REAL_ARITH_TAC),5,4,17,21,20,25,24,35,34,38,37;
                    ((DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool)
                     ((t:A->bool) DIFF (s:A->bool))
                     ==> (f:(A->bool)->real)
                         ((s:A->bool) UNION (t:A->bool)) =
                         (real_add:real->real->real)
                         ((f:(A->bool)->real) (s:A->bool))
                         ((f:(A->bool)->real)
                         ((t:A->bool) DIFF (s:A->bool))))
                    ==> ((DISJOINT:(A->bool)->(A->bool)->bool)
                         ((s:A->bool) INTER (t:A->bool))
                         ((t:A->bool) DIFF (s:A->bool))
                         ==> (f:(A->bool)->real) (t:A->bool) =
                             (real_add:real->real->real)
                             ((f:(A->bool)->real)
                             ((s:A->bool) INTER (t:A->bool)))
                             ((f:(A->bool)->real)
                             ((t:A->bool) DIFF (s:A->bool))))
                    ==> (f:(A->bool)->real)
                        ((s:A->bool) UNION (t:A->bool)) =
                        (real_sub:real->real->real)
                        ((real_add:real->real->real)
                         ((f:(A->bool)->real) (s:A->bool))
                        ((f:(A->bool)->real) (t:A->bool)))
                        ((f:(A->bool)->real)
                        ((s:A->bool) INTER (t:A->bool))) [39]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (thenl_ ANTS_TAC [SET_TAC []; DISCH_TAC])),5,4,17,21,20,25,24,35,34,36;
                    ((P:(A->bool)->bool) (s:A->bool) /\
                     (P:(A->bool)->bool) ((t:A->bool) DIFF (s:A->bool)) /\
                     (DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool)
                     ((t:A->bool) DIFF (s:A->bool))
                     ==> (f:(A->bool)->real)
                         ((s:A->bool) UNION
                          (t:A->bool) DIFF (s:A->bool)) =
                         (real_add:real->real->real)
                         ((f:(A->bool)->real) (s:A->bool))
                         ((f:(A->bool)->real)
                         ((t:A->bool) DIFF (s:A->bool))))
                    ==> ((P:(A->bool)->bool)
                         ((s:A->bool) INTER (t:A->bool)) /\
                         (P:(A->bool)->bool)
                         ((t:A->bool) DIFF (s:A->bool)) /\
                         (DISJOINT:(A->bool)->(A->bool)->bool)
                         ((s:A->bool) INTER (t:A->bool))
                         ((t:A->bool) DIFF (s:A->bool))
                         ==> (f:(A->bool)->real)
                             ((s:A->bool) INTER (t:A->bool) UNION
                              (t:A->bool) DIFF (s:A->bool)) =
                             (real_add:real->real->real)
                             ((f:(A->bool)->real)
                             ((s:A->bool) INTER (t:A->bool)))
                             ((f:(A->bool)->real)
                             ((t:A->bool) DIFF (s:A->bool))))
                    ==> (f:(A->bool)->real)
                        ((s:A->bool) UNION (t:A->bool)) =
                        (real_sub:real->real->real)
                        ((real_add:real->real->real)
                         ((f:(A->bool)->real) (s:A->bool))
                        ((f:(A->bool)->real) (t:A->bool)))
                        ((f:(A->bool)->real)
                        ((s:A->bool) INTER (t:A->bool))) [40]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [SET_RULE (parse_term "s UNION (t DIFF s) = s UNION t");
  SET_RULE (parse_term "(s INTER t) UNION (t DIFF s) = t")]),5,4,17,21,20,25,24,35,34,39;
                    (!(s:A->bool) (t:A->bool).
                         (P:(A->bool)->bool) (s:A->bool) /\
                         (P:(A->bool)->bool) (t:A->bool) /\
                         (DISJOINT:(A->bool)->(A->bool)->bool)
                         (s:A->bool)
                         (t:A->bool)
                         ==> (f:(A->bool)->real)
                             ((s:A->bool) UNION (t:A->bool)) =
                             (real_add:real->real->real)
                             ((f:(A->bool)->real) (s:A->bool))
                             ((f:(A->bool)->real) (t:A->bool)))
                    ==> (f:(A->bool)->real)
                        ((s:A->bool) UNION (t:A->bool)) =
                        (real_sub:real->real->real)
                        ((real_add:real->real->real)
                         ((f:(A->bool)->real) (s:A->bool))
                        ((f:(A->bool)->real) (t:A->bool)))
                        ((f:(A->bool)->real)
                        ((s:A->bool) INTER (t:A->bool))) [41]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_
       (MP_TAC
          (ISPECL
             [parse_term "s INTER t:A->bool"; parse_term "t DIFF s:A->bool"]
             th))
       (MP_TAC
          (ISPECL [parse_term "s:A->bool"; parse_term "t DIFF s:A->bool"] th)))),5,4,17,21,20,25,24,35,34,40;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!s t:A->bool. P s /\\ P t /\\ DISJOINT s t\n                                 ==> f(s UNION t):real = f(s) + f(t)")),6,5,4,17,21,20,25,24,35,34,41;
                  !(s:A->bool) (t:A->bool).
                      (P:(A->bool)->bool) (s:A->bool) /\
                      (P:(A->bool)->bool) (t:A->bool)
                      ==> (f:(A->bool)->real)
                          ((s:A->bool) UNION (t:A->bool)) =
                          (real_sub:real->real->real)
                          ((real_add:real->real->real)
                           ((f:(A->bool)->real) (s:A->bool))
                          ((f:(A->bool)->real) (t:A->bool)))
                          ((f:(A->bool)->real)
                          ((s:A->bool) INTER (t:A->bool))) [42]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,17,21,20,25,24,33;
                  !(t:A->bool).
                      (P:(A->bool)->bool) ((x:I->A->bool) (a:I)) /\
                      (P:(A->bool)->bool) (t:A->bool)
                      ==> (f:(A->bool)->real)
                          ((x:I->A->bool) (a:I) UNION (t:A->bool)) =
                          (real_sub:real->real->real)
                          ((real_add:real->real->real)
                           ((f:(A->bool)->real) ((x:I->A->bool) (a:I)))
                          ((f:(A->bool)->real) (t:A->bool)))
                          ((f:(A->bool)->real)
                          ((x:I->A->bool) (a:I) INTER (t:A->bool))) [43]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "(x:I->(A->bool)) a"), (parse_term "s:A->bool"))),6,5,4,17,21,20,25,24,42;
                  (P:(A->bool)->bool) ((x:I->A->bool) (a:I)) /\
                  (P:(A->bool)->bool)
                  ((UNIONS:((A->bool)->bool)->A->bool)
                  ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                   (x:I->A->bool)
                  (A:I->bool)))
                  ==> (f:(A->bool)->real)
                      ((x:I->A->bool) (a:I) UNION
                       (UNIONS:((A->bool)->bool)->A->bool)
                       ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                        (x:I->A->bool)
                       (A:I->bool))) =
                      (real_sub:real->real->real)
                      ((real_add:real->real->real)
                       ((f:(A->bool)->real) ((x:I->A->bool) (a:I)))
                      ((f:(A->bool)->real)
                      ((UNIONS:((A->bool)->bool)->A->bool)
                      ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                       (x:I->A->bool)
                      (A:I->bool)))))
                      ((f:(A->bool)->real)
                      ((x:I->A->bool) (a:I) INTER
                       (UNIONS:((A->bool)->bool)->A->bool)
                       ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                        (x:I->A->bool)
                       (A:I->bool)))) [44]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (SPEC_TAC
  ((parse_term "UNIONS(IMAGE (x:I->(A->bool)) A)"), (parse_term "t:A->bool"))),6,5,4,17,21,20,25,24,43;
                  (f:(A->bool)->real)
                  ((x:I->A->bool) (a:I) UNION
                   (UNIONS:((A->bool)->bool)->A->bool)
                   ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                    (x:I->A->bool)
                   (A:I->bool))) =
                  (real_sub:real->real->real)
                  ((real_add:real->real->real)
                   ((f:(A->bool)->real) ((x:I->A->bool) (a:I)))
                  ((f:(A->bool)->real)
                  ((UNIONS:((A->bool)->bool)->A->bool)
                  ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                   (x:I->A->bool)
                  (A:I->bool)))))
                  ((f:(A->bool)->real)
                  ((x:I->A->bool) (a:I) INTER
                   (UNIONS:((A->bool)->bool)->A->bool)
                   ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                    (x:I->A->bool)
                   (A:I->bool)))) [45] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "P(x a) /\\ P(UNIONS(IMAGE (x:I->(A->bool)) A))")
  MP_TAC),6,5,4,17,21,20,25,24,32,44;
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((FINITE :(I->bool)->bool) (A :I->bool)))
                     ((((=) :num->num->bool)
                       ((CARD :(I->bool)->num) (A :I->bool))) (n :num))))
                   ((((=) :real->real->bool)
                     (((real_sub :real->real->real)
                       (((real_add :real->real->real)
                         ((f :(A->bool)->real)
                          ((x :I->A->bool) (a :I))))
                        (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                          ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                           (\(v :I->bool).
                            (((?) :((I->bool)->bool)->bool)
                             (\(B :I->bool).
                              ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                 (v :I->bool))
                                ((((/\) :bool->bool->bool)
                                  ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                    (B :I->bool)) (A :I->bool)))
                                 (((~) :bool->bool)
                                  ((((=) :(I->bool)->(I->bool)->bool)
                                    (B :I->bool)) (EMPTY :I->bool)))))
                               (B :I->bool)))))))
                         (\(B :I->bool).
                          (((real_mul :real->real->real)
                            (((real_pow :real->num->real)
                              ((real_neg :real->real)
                               ((real_of_num :num->real)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((((+) :num->num->num)
                               ((CARD :(I->bool)->num) (B :I->bool)))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((f :(A->bool)->real)
                            ((INTERS :((A->bool)->bool)->A->bool)
                             (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                               (x :I->A->bool)) (B :I->bool)))))))))
                      (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                        ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                         (\(v :I->bool).
                          (((?) :((I->bool)->bool)->bool)
                           (\(B :I->bool).
                            ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                               (v :I->bool))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (A :I->bool)))
                               (((~) :bool->bool)
                                ((((=) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (EMPTY :I->bool)))))
                             (B :I->bool)))))))
                       (\(B :I->bool).
                        (((real_mul :real->real->real)
                          (((real_pow :real->num->real)
                            ((real_neg :real->real)
                             ((real_of_num :num->real)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((((+) :num->num->num)
                             ((CARD :(I->bool)->num) (B :I->bool)))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((f :(A->bool)->real)
                          ((INTERS :((A->bool)->bool)->A->bool)
                           (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (\(x' :I).
                              ((((INTER) :(A->bool)->(A->bool)->A->bool)
                                ((x :I->A->bool) (a :I)))
                               ((x :I->A->bool) (x' :I)))))
                            (B :I->bool)))))))))
                    (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                      ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                       (\(v :I->bool).
                        (((?) :((I->bool)->bool)->bool)
                         (\(B :I->bool).
                          ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                             (v :I->bool))
                            ((((/\) :bool->bool->bool)
                              ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                (B :I->bool))
                               ((((INSERT) :I->(I->bool)->I->bool)
                                 (a :I)) (A :I->bool))))
                             (((~) :bool->bool)
                              ((((=) :(I->bool)->(I->bool)->bool)
                                (B :I->bool)) (EMPTY :I->bool)))))
                           (B :I->bool)))))))
                     (\(B :I->bool).
                      (((real_mul :real->real->real)
                        (((real_pow :real->num->real)
                          ((real_neg :real->real)
                           ((real_of_num :num->real)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((((+) :num->num->num)
                           ((CARD :(I->bool)->num) (B :I->bool)))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))))
                       ((f :(A->bool)->real)
                        ((INTERS :((A->bool)->bool)->A->bool)
                         (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                           (x :I->A->bool)) (B :I->bool))))))))) [46]
                  proof
                    assume (FINITE:(I->bool)->bool) (A:I->bool) /\
                           (CARD:(I->bool)->num) (A:I->bool) = (n:num) [47];
                    ~(?(B:I->bool).
                          ((B:I->bool) SUBSET (A:I->bool) /\
                           ~((a:I) INSERT (B:I->bool) = {})) /\
                          (a:I) INSERT (B:I->bool) SUBSET (A:I->bool) /\
                          ~((a:I) INSERT (B:I->bool) = {})) [48]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,5,4,21,20,25,24,47;
                    ~(?(B:I->bool).
                          (B:I->bool) IN
                          {(a:I) INSERT (B:I->bool) | (B:I->bool) | 
                          (B:I->bool) SUBSET (A:I->bool) /\
                          ~((a:I) INSERT (B:I->bool) = {})} /\
                          (B:I->bool) SUBSET (A:I->bool) /\
                          ~((B:I->bool) = {})) [49]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXISTS_IN_GSPEC]),6,5,4,21,20,25,24,47,48;
                    ~(?(B:I->bool).
                          ((B:I->bool) SUBSET (A:I->bool) /\
                           ~((B:I->bool) = {})) /\
                          (B:I->bool) IN
                          {(a:I) INSERT (B:I->bool) | (B:I->bool) | 
                          (B:I->bool) SUBSET (A:I->bool) /\
                          ~((a:I) INSERT (B:I->bool) = {})}) [50]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [CONJ_SYM]),6,5,4,21,20,25,24,47,49;
                    (DISJOINT:((I->bool)->bool)->((I->bool)->bool)->bool)
                    {(B:I->bool) | (B:I->bool) SUBSET (A:I->bool) /\
                                   ~((B:I->bool) = {})}
                    {(a:I) INSERT (B:I->bool) | (B:I->bool) | 
                    (B:I->bool) SUBSET (A:I->bool) /\
                    ~((a:I) INSERT (B:I->bool) = {})} [51]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DISJOINT; EXISTS_IN_GSPEC]),6,5,4,21,20,25,24,47,50;
                    (DISJOINT:((I->bool)->bool)->((I->bool)->bool)->bool)
                    ((IMAGE:((I->bool)->I->bool)->((I->bool)->bool)->(I->bool)->bool)
                     (\(B:I->bool). (B:I->bool))
                    {(B:I->bool) | (B:I->bool) SUBSET (A:I->bool) /\
                                   ~((B:I->bool) = {})})
                    ((IMAGE:((I->bool)->I->bool)->((I->bool)->bool)->(I->bool)->bool)
                     (\(B:I->bool). (a:I) INSERT (B:I->bool))
                    {(B:I->bool) | (B:I->bool) SUBSET (A:I->bool) /\
                                   ~((a:I) INSERT (B:I->bool) = {})}) [52]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM SIMPLE_IMAGE_GEN]),6,5,4,21,20,25,24,47,51;
                    ((((/\) :bool->bool->bool)
                      ((FINITE :((I->bool)->bool)->bool)
                       (((IMAGE :((I->bool)->I->bool)->((I->bool)->bool)->(I->bool)->bool)
                         (\(B :I->bool). (B :I->bool)))
                        ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                         (\(v :I->bool).
                          (((?) :((I->bool)->bool)->bool)
                           (\(B :I->bool).
                            ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                               (v :I->bool))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (A :I->bool)))
                               (((~) :bool->bool)
                                ((((=) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (EMPTY :I->bool)))))
                             (B :I->bool)))))))))
                     ((((/\) :bool->bool->bool)
                       ((FINITE :((I->bool)->bool)->bool)
                        (((IMAGE :((I->bool)->I->bool)->((I->bool)->bool)->(I->bool)->bool)
                          (\(B :I->bool).
                           ((((INSERT) :I->(I->bool)->I->bool) (a :I))
                            (B :I->bool))))
                         ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                          (\(v :I->bool).
                           (((?) :((I->bool)->bool)->bool)
                            (\(B :I->bool).
                             ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                (v :I->bool))
                               ((((/\) :bool->bool->bool)
                                 ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (A :I->bool)))
                                (((~) :bool->bool)
                                 ((((=) :(I->bool)->(I->bool)->bool)
                                   ((((INSERT) :I->(I->bool)->I->bool)
                                     (a :I)) (B :I->bool)))
                                  (EMPTY :I->bool))))) (B :I->bool)))))))))
                      (((DISJOINT :((I->bool)->bool)->((I->bool)->bool)->bool)
                        (((IMAGE :((I->bool)->I->bool)->((I->bool)->bool)->(I->bool)->bool)
                          (\(B :I->bool). (B :I->bool)))
                         ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                          (\(v :I->bool).
                           (((?) :((I->bool)->bool)->bool)
                            (\(B :I->bool).
                             ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                (v :I->bool))
                               ((((/\) :bool->bool->bool)
                                 ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (A :I->bool)))
                                (((~) :bool->bool)
                                 ((((=) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (EMPTY :I->bool)))))
                              (B :I->bool))))))))
                       (((IMAGE :((I->bool)->I->bool)->((I->bool)->bool)->(I->bool)->bool)
                         (\(B :I->bool).
                          ((((INSERT) :I->(I->bool)->I->bool) (a :I))
                           (B :I->bool))))
                        ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                         (\(v :I->bool).
                          (((?) :((I->bool)->bool)->bool)
                           (\(B :I->bool).
                            ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                               (v :I->bool))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (A :I->bool)))
                               (((~) :bool->bool)
                                ((((=) :(I->bool)->(I->bool)->bool)
                                  ((((INSERT) :I->(I->bool)->I->bool)
                                    (a :I)) (B :I->bool)))
                                 (EMPTY :I->bool))))) (B :I->bool)))))))))) [53] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [Miz3_import_facts.get
     "@binding:100/inclusion_exclusion.ml:16:4:FINITE_SUBSETS_RESTRICT:0";
  FINITE_IMAGE]),6,5,4,21,20,25,24,47,52;
                    ((((/\) :bool->bool->bool)
                      ((FINITE :((I->bool)->bool)->bool)
                       ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                        (\(v :I->bool).
                         (((?) :((I->bool)->bool)->bool)
                          (\(B :I->bool).
                           ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                              (v :I->bool))
                             ((((/\) :bool->bool->bool)
                               ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                 (B :I->bool)) (A :I->bool)))
                              (((~) :bool->bool)
                               ((((=) :(I->bool)->(I->bool)->bool)
                                 (B :I->bool)) (EMPTY :I->bool)))))
                            (B :I->bool))))))))
                     ((((/\) :bool->bool->bool)
                       ((FINITE :((I->bool)->bool)->bool)
                        ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                         (\(v :I->bool).
                          (((?) :((I->bool)->bool)->bool)
                           (\(B :I->bool).
                            ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                               (v :I->bool))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (A :I->bool)))
                               (((~) :bool->bool)
                                ((((=) :(I->bool)->(I->bool)->bool)
                                  ((((INSERT) :I->(I->bool)->I->bool)
                                    (a :I)) (B :I->bool)))
                                 (EMPTY :I->bool)))))
                             ((((INSERT) :I->(I->bool)->I->bool)
                               (a :I)) (B :I->bool)))))))))
                      (((DISJOINT :((I->bool)->bool)->((I->bool)->bool)->bool)
                        ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                         (\(v :I->bool).
                          (((?) :((I->bool)->bool)->bool)
                           (\(B :I->bool).
                            ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                               (v :I->bool))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (A :I->bool)))
                               (((~) :bool->bool)
                                ((((=) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (EMPTY :I->bool)))))
                             (B :I->bool)))))))
                       ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                        (\(v :I->bool).
                         (((?) :((I->bool)->bool)->bool)
                          (\(B :I->bool).
                           ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                              (v :I->bool))
                             ((((/\) :bool->bool->bool)
                               ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                 (B :I->bool)) (A :I->bool)))
                              (((~) :bool->bool)
                               ((((=) :(I->bool)->(I->bool)->bool)
                                 ((((INSERT) :I->(I->bool)->I->bool)
                                   (a :I)) (B :I->bool)))
                                (EMPTY :I->bool)))))
                            ((((INSERT) :I->(I->bool)->I->bool) (a :I))
                             (B :I->bool)))))))))) [54]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [SIMPLE_IMAGE_GEN]),6,5,4,21,20,25,24,47,53;
                    !(B:I->bool).
                        ~((B:I->bool) = {})
                        ==> (B:I->bool) SUBSET (A:I->bool)
                        ==> (real_mul:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_neg:real->real)
                             ((real_of_num:num->real)1))
                            ((CARD:(I->bool)->num) (B:I->bool)))
                            ((f:(A->bool)->real)
                            ((x:I->A->bool) (a:I) INTER
                             (INTERS:((A->bool)->bool)->A->bool)
                             ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                              (x:I->A->bool)
                             (B:I->bool)))) =
                            (real_neg:real->real)
                            ((real_mul:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_neg:real->real)
                              ((real_of_num:num->real)1))
                             ((CARD:(I->bool)->num) (B:I->bool) + 1))
                            ((f:(A->bool)->real)
                            ((INTERS:((A->bool)->bool)->A->bool)
                            ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (\(x':I).
                                  (x:I->A->bool) (a:I) INTER
                                  (x:I->A->bool) (x':I))
                            (B:I->bool))))) [55]
                    proof
                      let B be I->bool;
                      assume ~((B:I->bool) = {}) [56];
                      assume (B:I->bool) SUBSET (A:I->bool) [57];
                      (x:I->A->bool) (a:I) INTER
                      {(y:A) | !(x':I).
                                   (x':I) IN (B:I->bool)
                                   ==> (y:A) IN (x:I->A->bool) (x':I)} =
                      {(y:A) | !(x':I).
                                   (x':I) IN (B:I->bool)
                                   ==> (y:A) IN
                                       (x:I->A->bool) (a:I) INTER
                                       (x:I->A->bool) (x':I)} [58]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,5,4,21,20,25,24,47,57,56;
                      (x:I->A->bool) (a:I) INTER
                      (INTERS:((A->bool)->bool)->A->bool)
                      ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                       (x:I->A->bool)
                      (B:I->bool)) =
                      (INTERS:((A->bool)->bool)->A->bool)
                      ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                       (\(x':I).
                            (x:I->A->bool) (a:I) INTER
                            (x:I->A->bool) (x':I))
                      (B:I->bool)) [59]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INTERS_IMAGE]),6,5,4,21,20,25,24,47,57,56,58;
                      (f:(A->bool)->real)
                      ((x:I->A->bool) (a:I) INTER
                       (INTERS:((A->bool)->bool)->A->bool)
                       ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                        (x:I->A->bool)
                       (B:I->bool))) =
                      (f:(A->bool)->real)
                      ((INTERS:((A->bool)->bool)->A->bool)
                      ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                       (\(x':I).
                            (x:I->A->bool) (a:I) INTER
                            (x:I->A->bool) (x':I))
                      (B:I->bool))) [60]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),6,5,4,21,20,25,24,47,57,56,59;
                      (real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_neg:real->real)
                       ((real_of_num:num->real)1))
                      ((CARD:(I->bool)->num) (B:I->bool)))
                      ((f:(A->bool)->real)
                      ((x:I->A->bool) (a:I) INTER
                       (INTERS:((A->bool)->bool)->A->bool)
                       ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                        (x:I->A->bool)
                       (B:I->bool)))) =
                      (real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_neg:real->real)
                       ((real_of_num:num->real)1))
                      ((CARD:(I->bool)->num) (B:I->bool)))
                      ((f:(A->bool)->real)
                      ((INTERS:((A->bool)->bool)->A->bool)
                      ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                       (\(x':I).
                            (x:I->A->bool) (a:I) INTER
                            (x:I->A->bool) (x':I))
                      (B:I->bool)))) [61]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),6,5,4,21,20,25,24,47,57,56,60;
                      (real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_neg:real->real)
                       ((real_of_num:num->real)1))
                      ((CARD:(I->bool)->num) (B:I->bool)))
                      ((f:(A->bool)->real)
                      ((x:I->A->bool) (a:I) INTER
                       (INTERS:((A->bool)->bool)->A->bool)
                       ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                        (x:I->A->bool)
                       (B:I->bool)))) =
                      (real_neg:real->real)
                      ((real_neg:real->real)
                      ((real_mul:real->real->real)
                       ((real_mul:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_neg:real->real)
                         ((real_of_num:num->real)1))
                        ((CARD:(I->bool)->num) (B:I->bool)))
                       ((real_of_num:num->real)1))
                      ((f:(A->bool)->real)
                      ((INTERS:((A->bool)->bool)->A->bool)
                      ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                       (\(x':I).
                            (x:I->A->bool) (a:I) INTER
                            (x:I->A->bool) (x':I))
                      (B:I->bool)))))) [62]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_NEG_NEG; REAL_MUL_RID]),6,5,4,21,20,25,24,47,57,56,61;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_POW_ADD; REAL_POW_1; REAL_MUL_RNEG; REAL_MUL_LNEG]),6,5,4,21,20,25,24,47,57,56,62;
                    !(B:I->bool).
                        (B:I->bool) SUBSET (A:I->bool) /\
                        ~((B:I->bool) = {})
                        ==> (real_mul:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_neg:real->real)
                             ((real_of_num:num->real)1))
                            ((CARD:(I->bool)->num) (B:I->bool)))
                            ((f:(A->bool)->real)
                            ((x:I->A->bool) (a:I) INTER
                             (INTERS:((A->bool)->bool)->A->bool)
                             ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                              (x:I->A->bool)
                             (B:I->bool)))) =
                            (real_neg:real->real)
                            ((real_mul:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_neg:real->real)
                              ((real_of_num:num->real)1))
                             ((CARD:(I->bool)->num) (B:I->bool) + 1))
                            ((f:(A->bool)->real)
                            ((INTERS:((A->bool)->bool)->A->bool)
                            ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (\(x':I).
                                  (x:I->A->bool) (a:I) INTER
                                  (x:I->A->bool) (x':I))
                            (B:I->bool))))) [63]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT STRIP_TAC),6,5,4,21,20,25,24,47,55;
                    !(x':I->bool).
                        (x':I->bool) IN
                        {(B:I->bool) | (B:I->bool) SUBSET (A:I->bool) /\
                                       ~((B:I->bool) = {})}
                        ==> (\(B:I->bool).
                                 (real_mul:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_neg:real->real)
                                  ((real_of_num:num->real)1))
                                 ((CARD:(I->bool)->num) (B:I->bool)))
                                 ((f:(A->bool)->real)
                                 ((INTERS:((A->bool)->bool)->A->bool)
                                 ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                                  (x:I->A->bool)
                                 ((a:I) INSERT (B:I->bool))))))
                            (x':I->bool) =
                            (\(x':I->bool).
                                 (real_neg:real->real)
                                 ((real_mul:real->real->real)
                                  ((real_pow:real->num->real)
                                   ((real_neg:real->real)
                                   ((real_of_num:num->real)1))
                                  ((CARD:(I->bool)->num) (x':I->bool) +
                                   1))
                                 ((f:(A->bool)->real)
                                 ((INTERS:((A->bool)->bool)->A->bool)
                                 ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                                  (\(x':I).
                                       (x:I->A->bool) (a:I) INTER
                                       (x:I->A->bool) (x':I))
                                 (x':I->bool))))))
                            (x':I->bool) [64]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMAGE_CLAUSES; INTERS_INSERT; o_DEF; FORALL_IN_GSPEC])),6,5,4,21,20,25,24,47,63;
                    ((((=) :real->real->bool)
                      (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                        ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                         (\(v :I->bool).
                          (((?) :((I->bool)->bool)->bool)
                           (\(B :I->bool).
                            ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                               (v :I->bool))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (A :I->bool)))
                               (((~) :bool->bool)
                                ((((=) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (EMPTY :I->bool)))))
                             (B :I->bool)))))))
                       (\(B :I->bool).
                        (((real_mul :real->real->real)
                          (((real_pow :real->num->real)
                            ((real_neg :real->real)
                             ((real_of_num :num->real)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((CARD :(I->bool)->num) (B :I->bool))))
                         ((f :(A->bool)->real)
                          ((INTERS :((A->bool)->bool)->A->bool)
                           (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x :I->A->bool))
                            ((((INSERT) :I->(I->bool)->I->bool) (a :I))
                             (B :I->bool)))))))))
                     (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                       ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                        (\(v :I->bool).
                         (((?) :((I->bool)->bool)->bool)
                          (\(B :I->bool).
                           ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                              (v :I->bool))
                             ((((/\) :bool->bool->bool)
                               ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                 (B :I->bool)) (A :I->bool)))
                              (((~) :bool->bool)
                               ((((=) :(I->bool)->(I->bool)->bool)
                                 (B :I->bool)) (EMPTY :I->bool)))))
                            (B :I->bool)))))))
                      (\(x' :I->bool).
                       ((real_neg :real->real)
                        (((real_mul :real->real->real)
                          (((real_pow :real->num->real)
                            ((real_neg :real->real)
                             ((real_of_num :num->real)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((((+) :num->num->num)
                             ((CARD :(I->bool)->num) (x' :I->bool)))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((f :(A->bool)->real)
                          ((INTERS :((A->bool)->bool)->A->bool)
                           (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (\(x' :I).
                              ((((INTER) :(A->bool)->(A->bool)->A->bool)
                                ((x :I->A->bool) (a :I)))
                               ((x :I->A->bool) (x' :I)))))
                            (x' :I->bool))))))))) [65]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_EQ),6,5,4,21,20,25,24,47,64;
                    ((((=) :real->real->bool)
                      (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                        ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                         (\(v :I->bool).
                          (((?) :((I->bool)->bool)->bool)
                           (\(B :I->bool).
                            ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                               (v :I->bool))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (A :I->bool)))
                               (((~) :bool->bool)
                                ((((=) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (EMPTY :I->bool)))))
                             (B :I->bool)))))))
                       (\(B :I->bool).
                        (((real_mul :real->real->real)
                          (((real_pow :real->num->real)
                            ((real_neg :real->real)
                             ((real_of_num :num->real)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((CARD :(I->bool)->num) (B :I->bool))))
                         ((f :(A->bool)->real)
                          ((INTERS :((A->bool)->bool)->A->bool)
                           (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x :I->A->bool))
                            ((((INSERT) :I->(I->bool)->I->bool) (a :I))
                             (B :I->bool)))))))))
                     ((real_neg :real->real)
                      (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                        ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                         (\(v :I->bool).
                          (((?) :((I->bool)->bool)->bool)
                           (\(B :I->bool).
                            ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                               (v :I->bool))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (A :I->bool)))
                               (((~) :bool->bool)
                                ((((=) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (EMPTY :I->bool)))))
                             (B :I->bool)))))))
                       (\(B :I->bool).
                        (((real_mul :real->real->real)
                          (((real_pow :real->num->real)
                            ((real_neg :real->real)
                             ((real_of_num :num->real)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((((+) :num->num->num)
                             ((CARD :(I->bool)->num) (B :I->bool)))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((f :(A->bool)->real)
                          ((INTERS :((A->bool)->bool)->A->bool)
                           (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (\(x' :I).
                              ((((INTER) :(A->bool)->(A->bool)->A->bool)
                                ((x :I->A->bool) (a :I)))
                               ((x :I->A->bool) (x' :I)))))
                            (B :I->bool))))))))) [66]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM SUM_NEG]),6,5,4,21,20,25,24,47,65;
                    ((((=) :real->real->bool)
                      (((real_sub :real->real->real)
                        ((f :(A->bool)->real) ((x :I->A->bool) (a :I))))
                       (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                         ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                          (\(v :I->bool).
                           (((?) :((I->bool)->bool)->bool)
                            (\(B :I->bool).
                             ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                (v :I->bool))
                               ((((/\) :bool->bool->bool)
                                 ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (A :I->bool)))
                                (((~) :bool->bool)
                                 ((((=) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (EMPTY :I->bool)))))
                              (B :I->bool)))))))
                        (\(B :I->bool).
                         (((real_mul :real->real->real)
                           (((real_pow :real->num->real)
                             ((real_neg :real->real)
                              ((real_of_num :num->real)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((((+) :num->num->num)
                              ((CARD :(I->bool)->num) (B :I->bool)))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((f :(A->bool)->real)
                           ((INTERS :((A->bool)->bool)->A->bool)
                            (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                              (\(x' :I).
                               ((((INTER) :(A->bool)->(A->bool)->A->bool)
                                 ((x :I->A->bool) (a :I)))
                                ((x :I->A->bool) (x' :I)))))
                             (B :I->bool)))))))))
                     (((real_add :real->real->real)
                       ((f :(A->bool)->real) ((x :I->A->bool) (a :I))))
                      (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                        ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                         (\(v :I->bool).
                          (((?) :((I->bool)->bool)->bool)
                           (\(B :I->bool).
                            ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                               (v :I->bool))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (A :I->bool)))
                               (((~) :bool->bool)
                                ((((=) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (EMPTY :I->bool)))))
                             (B :I->bool)))))))
                       (\(B :I->bool).
                        (((real_mul :real->real->real)
                          (((real_pow :real->num->real)
                            ((real_neg :real->real)
                             ((real_of_num :num->real)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((CARD :(I->bool)->num) (B :I->bool))))
                         ((f :(A->bool)->real)
                          ((INTERS :((A->bool)->bool)->A->bool)
                           (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x :I->A->bool))
                            ((((INSERT) :I->(I->bool)->I->bool) (a :I))
                             (B :I->bool)))))))))) [67]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ARITH (parse_term "x - a:real = x + b <=> b = --a")]),6,5,4,21,20,25,24,47,66;
                    (((!) :((I->bool)->bool)->bool)
                     (\(x :I->bool).
                      (((!) :((I->bool)->bool)->bool)
                       (\(y :I->bool).
                        ((((==>) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((((IN) :(I->bool)->((I->bool)->bool)->bool)
                              (x :I->bool))
                             ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                              (\(v :I->bool).
                               (((?) :((I->bool)->bool)->bool)
                                (\(B :I->bool).
                                 ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                    (v :I->bool))
                                   ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                     (B :I->bool)) (A :I->bool)))
                                  (B :I->bool))))))))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :(I->bool)->((I->bool)->bool)->bool)
                               (y :I->bool))
                              ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                               (\(v :I->bool).
                                (((?) :((I->bool)->bool)->bool)
                                 (\(B :I->bool).
                                  ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                     (v :I->bool))
                                    ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                      (B :I->bool)) (A :I->bool)))
                                   (B :I->bool))))))))
                            ((((=) :(I->bool)->(I->bool)->bool)
                              ((\(B :I->bool).
                                ((((INSERT) :I->(I->bool)->I->bool)
                                  (a :I)) (B :I->bool))) (x :I->bool)))
                             ((\(B :I->bool).
                               ((((INSERT) :I->(I->bool)->I->bool)
                                 (a :I)) (B :I->bool))) (y :I->bool))))))
                         ((((=) :(I->bool)->(I->bool)->bool)
                           (x :I->bool)) (y :I->bool))))))) [68]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC [])),6,5,4,21,20,25,24,47;
                    !(B:I->bool).
                        (B:I->bool) SUBSET (A:I->bool)
                        ==> (real_mul:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_neg:real->real)
                             ((real_of_num:num->real)1))
                            ((CARD:(I->bool)->num) (B:I->bool)))
                            ((f:(A->bool)->real)
                            ((INTERS:((A->bool)->bool)->A->bool)
                            ((x:I->A->bool) (a:I) INSERT
                             (IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x:I->A->bool)
                             (B:I->bool)))) =
                            (real_mul:real->real->real)
                            ((real_mul:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_neg:real->real)
                              ((real_of_num:num->real)1))
                             ((CARD:(I->bool)->num)
                             ((a:I) INSERT (B:I->bool))))
                            ((real_neg:real->real)
                            ((real_of_num:num->real)1)))
                            ((f:(A->bool)->real)
                            ((INTERS:((A->bool)->bool)->A->bool)
                            ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x:I->A->bool)
                            ((a:I) INSERT (B:I->bool))))) [69]
                    proof
                      let B be I->bool;
                      (B:I->bool) SUBSET (A:I->bool)
                      ==> (real_mul:real->real->real)
                          ((real_pow:real->num->real)
                           ((real_neg:real->real)
                           ((real_of_num:num->real)1))
                          ((CARD:(I->bool)->num) (B:I->bool)))
                          ((f:(A->bool)->real)
                          ((INTERS:((A->bool)->bool)->A->bool)
                          ((x:I->A->bool) (a:I) INSERT
                           (IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                           (x:I->A->bool)
                           (B:I->bool)))) =
                          (real_mul:real->real->real)
                          ((real_mul:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_neg:real->real)
                            ((real_of_num:num->real)1))
                           ((CARD:(I->bool)->num)
                           ((a:I) INSERT (B:I->bool))))
                          ((real_neg:real->real)
                          ((real_of_num:num->real)1)))
                          ((f:(A->bool)->real)
                          ((INTERS:((A->bool)->bool)->A->bool)
                          ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                           (x:I->A->bool)
                          ((a:I) INSERT (B:I->bool))))) [70]
                      proof
                        assume (B:I->bool) SUBSET (A:I->bool) [71];
                        (FINITE:(I->bool)->bool) (B:I->bool) [72]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [FINITE_SUBSET]),6,5,4,21,20,25,24,47,71;
                        (FINITE:(I->bool)->bool) (B:I->bool)
                        ==> (real_mul:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_neg:real->real)
                             ((real_of_num:num->real)1))
                            ((CARD:(I->bool)->num) (B:I->bool)))
                            ((f:(A->bool)->real)
                            ((INTERS:((A->bool)->bool)->A->bool)
                            ((x:I->A->bool) (a:I) INSERT
                             (IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x:I->A->bool)
                             (B:I->bool)))) =
                            (real_mul:real->real->real)
                            ((real_mul:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_neg:real->real)
                              ((real_of_num:num->real)1))
                             ((CARD:(I->bool)->num)
                             ((a:I) INSERT (B:I->bool))))
                            ((real_neg:real->real)
                            ((real_of_num:num->real)1)))
                            ((f:(A->bool)->real)
                            ((INTERS:((A->bool)->bool)->A->bool)
                            ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x:I->A->bool)
                            ((a:I) INSERT (B:I->bool))))) [73]
                        proof
                          assume (FINITE:(I->bool)->bool) (B:I->bool) [74];
                          (a:I) IN (B:I->bool)
                          ==> (real_mul:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_neg:real->real)
                               ((real_of_num:num->real)1))
                              ((CARD:(I->bool)->num) (B:I->bool)))
                              ((f:(A->bool)->real)
                              ((INTERS:((A->bool)->bool)->A->bool)
                              ((x:I->A->bool) (a:I) INSERT
                               (IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                               (x:I->A->bool)
                               (B:I->bool)))) =
                              (real_mul:real->real->real)
                              ((real_mul:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_neg:real->real)
                                ((real_of_num:num->real)1))
                               ((CARD:(I->bool)->num) (B:I->bool)))
                              ((real_neg:real->real)
                              ((real_of_num:num->real)1)))
                              ((f:(A->bool)->real)
                              ((INTERS:((A->bool)->bool)->A->bool)
                              ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                               (x:I->A->bool)
                              ((a:I) INSERT (B:I->bool))))) [75]
                          proof
                            assume (a:I) IN (B:I->bool) [76];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM SET_TAC []),6,5,4,21,20,25,24,47,71,74,76;
                          ~((a:I) IN (B:I->bool))
                          ==> (real_mul:real->real->real)
                              ((real_pow:real->num->real)
                               ((real_neg:real->real)
                               ((real_of_num:num->real)1))
                              ((CARD:(I->bool)->num) (B:I->bool)))
                              ((f:(A->bool)->real)
                              ((INTERS:((A->bool)->bool)->A->bool)
                              ((x:I->A->bool) (a:I) INSERT
                               (IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                               (x:I->A->bool)
                               (B:I->bool)))) =
                              (real_mul:real->real->real)
                              ((real_mul:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_neg:real->real)
                                ((real_of_num:num->real)1))
                               ((SUC:num->num)
                               ((CARD:(I->bool)->num) (B:I->bool))))
                              ((real_neg:real->real)
                              ((real_of_num:num->real)1)))
                              ((f:(A->bool)->real)
                              ((INTERS:((A->bool)->bool)->A->bool)
                              ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                               (x:I->A->bool)
                              ((a:I) INSERT (B:I->bool))))) [77]
                          proof
                            assume ~((a:I) IN (B:I->bool)) [78];
                            (real_mul:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_neg:real->real)
                             ((real_of_num:num->real)1))
                            ((CARD:(I->bool)->num) (B:I->bool)))
                            ((f:(A->bool)->real)
                            ((INTERS:((A->bool)->bool)->A->bool)
                            ((x:I->A->bool) (a:I) INSERT
                             (IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x:I->A->bool)
                             (B:I->bool)))) =
                            (real_mul:real->real->real)
                            ((real_mul:real->real->real)
                             ((real_mul:real->real->real)
                              ((real_neg:real->real)
                              ((real_of_num:num->real)1))
                             ((real_pow:real->num->real)
                              ((real_neg:real->real)
                              ((real_of_num:num->real)1))
                             ((CARD:(I->bool)->num) (B:I->bool))))
                            ((real_neg:real->real)
                            ((real_of_num:num->real)1)))
                            ((f:(A->bool)->real)
                            ((INTERS:((A->bool)->bool)->A->bool)
                            ((x:I->A->bool) (a:I) INSERT
                             (IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x:I->A->bool)
                             (B:I->bool)))) [79]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REAL_ARITH_TAC),6,5,4,21,20,25,24,47,71,74,78;
                            (real_mul:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_neg:real->real)
                             ((real_of_num:num->real)1))
                            ((CARD:(I->bool)->num) (B:I->bool)))
                            ((f:(A->bool)->real)
                            ((INTERS:((A->bool)->bool)->A->bool)
                            ((x:I->A->bool) (a:I) INSERT
                             (IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x:I->A->bool)
                             (B:I->bool)))) =
                            (real_mul:real->real->real)
                            ((real_mul:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_neg:real->real)
                              ((real_of_num:num->real)1))
                             ((SUC:num->num)
                             ((CARD:(I->bool)->num) (B:I->bool))))
                            ((real_neg:real->real)
                            ((real_of_num:num->real)1)))
                            ((f:(A->bool)->real)
                            ((INTERS:((A->bool)->bool)->A->bool)
                            ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x:I->A->bool)
                            ((a:I) INSERT (B:I->bool))))) [80]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMAGE_CLAUSES; real_pow]),6,5,4,21,20,25,24,47,71,74,78,79;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,5,4,21,20,25,24,47,71,74,78,80;
                          (real_mul:real->real->real)
                          ((real_pow:real->num->real)
                           ((real_neg:real->real)
                           ((real_of_num:num->real)1))
                          ((CARD:(I->bool)->num) (B:I->bool)))
                          ((f:(A->bool)->real)
                          ((INTERS:((A->bool)->bool)->A->bool)
                          ((x:I->A->bool) (a:I) INSERT
                           (IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                           (x:I->A->bool)
                           (B:I->bool)))) =
                          (real_mul:real->real->real)
                          ((real_mul:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_neg:real->real)
                            ((real_of_num:num->real)1))
                           (if (a:I) IN (B:I->bool)
                            then (CARD:(I->bool)->num) (B:I->bool)
                            else (SUC:num->num)
                                 ((CARD:(I->bool)->num) (B:I->bool))))
                          ((real_neg:real->real)
                          ((real_of_num:num->real)1)))
                          ((f:(A->bool)->real)
                          ((INTERS:((A->bool)->bool)->A->bool)
                          ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                           (x:I->A->bool)
                          ((a:I) INSERT (B:I->bool))))) [81]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),6,5,4,21,20,25,24,47,71,74,75,77;
                          (real_mul:real->real->real)
                          ((real_pow:real->num->real)
                           ((real_neg:real->real)
                           ((real_of_num:num->real)1))
                          ((CARD:(I->bool)->num) (B:I->bool)))
                          ((f:(A->bool)->real)
                          ((INTERS:((A->bool)->bool)->A->bool)
                          ((x:I->A->bool) (a:I) INSERT
                           (IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                           (x:I->A->bool)
                           (B:I->bool)))) =
                          (real_mul:real->real->real)
                          ((real_mul:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_neg:real->real)
                            ((real_of_num:num->real)1))
                           ((CARD:(I->bool)->num)
                           ((a:I) INSERT (B:I->bool))))
                          ((real_neg:real->real)
                          ((real_of_num:num->real)1)))
                          ((f:(A->bool)->real)
                          ((INTERS:((A->bool)->bool)->A->bool)
                          ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                           (x:I->A->bool)
                          ((a:I) INSERT (B:I->bool))))) [82]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_CLAUSES; REAL_POW_ADD; real_pow]),6,5,4,21,20,25,24,47,71,74,81;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),6,5,4,21,20,25,24,47,71,74,82;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE(B:I->bool)") ASSUME_TAC),6,5,4,21,20,25,24,47,71,72,73;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),6,5,4,21,20,25,24,47,70;
                    !(x':I->bool).
                        (x':I->bool) IN
                        {(B:I->bool) | (B:I->bool) SUBSET (A:I->bool)}
                        ==> (\(B:I->bool).
                                 (real_mul:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_neg:real->real)
                                  ((real_of_num:num->real)1))
                                 ((CARD:(I->bool)->num) (B:I->bool)))
                                 ((f:(A->bool)->real)
                                 ((INTERS:((A->bool)->bool)->A->bool)
                                 ((x:I->A->bool) (a:I) INSERT
                                  (IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                                  (x:I->A->bool)
                                  (B:I->bool)))))
                            (x':I->bool) =
                            (\(x':I->bool).
                                 (real_mul:real->real->real)
                                 ((real_pow:real->num->real)
                                  ((real_neg:real->real)
                                  ((real_of_num:num->real)1))
                                 ((CARD:(I->bool)->num)
                                  ((a:I) INSERT (x':I->bool)) +
                                  1))
                                 ((f:(A->bool)->real)
                                 ((INTERS:((A->bool)->bool)->A->bool)
                                 ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                                  (x:I->A->bool)
                                 ((a:I) INSERT (x':I->bool))))))
                            (x':I->bool) [83]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_IN_GSPEC; REAL_POW_ADD; REAL_POW_1])),6,5,4,21,20,25,24,47,69;
                    ((((=) :real->real->bool)
                      (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                        ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                         (\(v :I->bool).
                          (((?) :((I->bool)->bool)->bool)
                           (\(B :I->bool).
                            ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                               (v :I->bool))
                              ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                (B :I->bool)) (A :I->bool)))
                             (B :I->bool)))))))
                       (\(B :I->bool).
                        (((real_mul :real->real->real)
                          (((real_pow :real->num->real)
                            ((real_neg :real->real)
                             ((real_of_num :num->real)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((CARD :(I->bool)->num) (B :I->bool))))
                         ((f :(A->bool)->real)
                          ((INTERS :((A->bool)->bool)->A->bool)
                           ((((INSERT) :(A->bool)->((A->bool)->bool)->(A->bool)->bool)
                             ((x :I->A->bool) (a :I)))
                            (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                              (x :I->A->bool)) (B :I->bool)))))))))
                     (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                       ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                        (\(v :I->bool).
                         (((?) :((I->bool)->bool)->bool)
                          (\(B :I->bool).
                           ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                              (v :I->bool))
                             ((((SUBSET) :(I->bool)->(I->bool)->bool)
                               (B :I->bool)) (A :I->bool)))
                            (B :I->bool)))))))
                      (\(x' :I->bool).
                       (((real_mul :real->real->real)
                         (((real_pow :real->num->real)
                           ((real_neg :real->real)
                            ((real_of_num :num->real)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((((+) :num->num->num)
                            ((CARD :(I->bool)->num)
                             ((((INSERT) :I->(I->bool)->I->bool)
                               (a :I)) (x' :I->bool))))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((f :(A->bool)->real)
                         ((INTERS :((A->bool)->bool)->A->bool)
                          (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                            (x :I->A->bool))
                           ((((INSERT) :I->(I->bool)->I->bool) (a :I))
                            (x' :I->bool))))))))) [84]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_EQ),6,5,4,21,20,25,24,47,83;
                    ((((=) :real->real->bool)
                      (((real_add :real->real->real)
                        ((f :(A->bool)->real) ((x :I->A->bool) (a :I))))
                       (((real_sub :real->real->real)
                         (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                           ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                            (\(v :I->bool).
                             (((?) :((I->bool)->bool)->bool)
                              (\(B :I->bool).
                               ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                  (v :I->bool))
                                 ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (A :I->bool)))
                                (B :I->bool)))))))
                          (\(B :I->bool).
                           (((real_mul :real->real->real)
                             (((real_pow :real->num->real)
                               ((real_neg :real->real)
                                ((real_of_num :num->real)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))
                              ((CARD :(I->bool)->num) (B :I->bool))))
                            ((f :(A->bool)->real)
                             ((INTERS :((A->bool)->bool)->A->bool)
                              ((((INSERT) :(A->bool)->((A->bool)->bool)->(A->bool)->bool)
                                ((x :I->A->bool) (a :I)))
                               (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                                 (x :I->A->bool)) (B :I->bool)))))))))
                        ((f :(A->bool)->real) ((x :I->A->bool) (a :I))))))
                     (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                       ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                        (\(v :I->bool).
                         (((?) :((I->bool)->bool)->bool)
                          (\(B :I->bool).
                           ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                              (v :I->bool))
                             ((((SUBSET) :(I->bool)->(I->bool)->bool)
                               (B :I->bool)) (A :I->bool)))
                            (B :I->bool)))))))
                      (\(x' :I->bool).
                       (((real_mul :real->real->real)
                         (((real_pow :real->num->real)
                           ((real_neg :real->real)
                            ((real_of_num :num->real)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((((+) :num->num->num)
                            ((CARD :(I->bool)->num)
                             ((((INSERT) :I->(I->bool)->I->bool)
                               (a :I)) (x' :I->bool))))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((f :(A->bool)->real)
                         ((INTERS :((A->bool)->bool)->A->bool)
                          (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                            (x :I->A->bool))
                           ((((INSERT) :I->(I->bool)->I->bool) (a :I))
                            (x' :I->bool))))))))) [85]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_SUB_ADD2]),6,5,4,21,20,25,24,47,84;
                    ((((=) :real->real->bool)
                      (((real_add :real->real->real)
                        ((f :(A->bool)->real) ((x :I->A->bool) (a :I))))
                       (((real_sub :real->real->real)
                         (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                           ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                            (\(v :I->bool).
                             (((?) :((I->bool)->bool)->bool)
                              (\(B :I->bool).
                               ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                  (v :I->bool))
                                 ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (A :I->bool)))
                                (B :I->bool)))))))
                          (\(B :I->bool).
                           (((real_mul :real->real->real)
                             (((real_pow :real->num->real)
                               ((real_neg :real->real)
                                ((real_of_num :num->real)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))
                              ((CARD :(I->bool)->num) (B :I->bool))))
                            ((f :(A->bool)->real)
                             ((INTERS :((A->bool)->bool)->A->bool)
                              ((((INSERT) :(A->bool)->((A->bool)->bool)->(A->bool)->bool)
                                ((x :I->A->bool) (a :I)))
                               (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                                 (x :I->A->bool)) (B :I->bool)))))))))
                        (((real_mul :real->real->real)
                          (((real_pow :real->num->real)
                            ((real_neg :real->real)
                             ((real_of_num :num->real)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((CARD :(I->bool)->num) (EMPTY :I->bool))))
                         ((f :(A->bool)->real)
                          ((INTERS :((A->bool)->bool)->A->bool)
                           ((((INSERT) :(A->bool)->((A->bool)->bool)->(A->bool)->bool)
                             ((x :I->A->bool) (a :I)))
                            (EMPTY :(A->bool)->bool))))))))
                     (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                       ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                        (\(v :I->bool).
                         (((?) :((I->bool)->bool)->bool)
                          (\(B :I->bool).
                           ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                              (v :I->bool))
                             ((((SUBSET) :(I->bool)->(I->bool)->bool)
                               (B :I->bool)) (A :I->bool)))
                            (B :I->bool)))))))
                      ((((o) :((I->bool)->real)->((I->bool)->I->bool)->(I->bool)->real)
                        (\(B :I->bool).
                         (((real_mul :real->real->real)
                           (((real_pow :real->num->real)
                             ((real_neg :real->real)
                              ((real_of_num :num->real)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((((+) :num->num->num)
                              ((CARD :(I->bool)->num) (B :I->bool)))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((f :(A->bool)->real)
                           ((INTERS :((A->bool)->bool)->A->bool)
                            (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                              (x :I->A->bool)) (B :I->bool)))))))
                       (\(B :I->bool).
                        ((((INSERT) :I->(I->bool)->I->bool) (a :I))
                         (B :I->bool)))))) [86]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [o_DEF; INTERS_1; CARD_CLAUSES; real_pow; REAL_MUL_LID]),6,5,4,21,20,25,24,47,85;
                    ((((==>) :bool->bool->bool)
                      ((((=) :real->real->bool)
                        (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                          (((IMAGE :((I->bool)->I->bool)->((I->bool)->bool)->(I->bool)->bool)
                            (\(B :I->bool).
                             ((((INSERT) :I->(I->bool)->I->bool)
                               (a :I)) (B :I->bool))))
                           ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                            (\(v :I->bool).
                             (((?) :((I->bool)->bool)->bool)
                              (\(B :I->bool).
                               ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                  (v :I->bool))
                                 ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (A :I->bool)))
                                (B :I->bool))))))))
                         (\(B :I->bool).
                          (((real_mul :real->real->real)
                            (((real_pow :real->num->real)
                              ((real_neg :real->real)
                               ((real_of_num :num->real)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((((+) :num->num->num)
                               ((CARD :(I->bool)->num) (B :I->bool)))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((f :(A->bool)->real)
                            ((INTERS :((A->bool)->bool)->A->bool)
                             (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                               (x :I->A->bool)) (B :I->bool))))))))
                       (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                         ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                          (\(v :I->bool).
                           (((?) :((I->bool)->bool)->bool)
                            (\(B :I->bool).
                             ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                (v :I->bool))
                               ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                 (B :I->bool)) (A :I->bool)))
                              (B :I->bool)))))))
                        ((((o) :((I->bool)->real)->((I->bool)->I->bool)->(I->bool)->real)
                          (\(B :I->bool).
                           (((real_mul :real->real->real)
                             (((real_pow :real->num->real)
                               ((real_neg :real->real)
                                ((real_of_num :num->real)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))
                              ((((+) :num->num->num)
                                ((CARD :(I->bool)->num) (B :I->bool)))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((f :(A->bool)->real)
                             ((INTERS :((A->bool)->bool)->A->bool)
                              (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                                (x :I->A->bool)) (B :I->bool)))))))
                         (\(B :I->bool).
                          ((((INSERT) :I->(I->bool)->I->bool) (a :I))
                           (B :I->bool)))))))
                     ((((=) :real->real->bool)
                       (((real_add :real->real->real)
                         ((f :(A->bool)->real)
                          ((x :I->A->bool) (a :I))))
                        (((real_sub :real->real->real)
                          (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                            ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                             (\(v :I->bool).
                              (((?) :((I->bool)->bool)->bool)
                               (\(B :I->bool).
                                ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                   (v :I->bool))
                                  ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                    (B :I->bool)) (A :I->bool)))
                                 (B :I->bool)))))))
                           (\(B :I->bool).
                            (((real_mul :real->real->real)
                              (((real_pow :real->num->real)
                                ((real_neg :real->real)
                                 ((real_of_num :num->real)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))
                               ((CARD :(I->bool)->num) (B :I->bool))))
                             ((f :(A->bool)->real)
                              ((INTERS :((A->bool)->bool)->A->bool)
                               ((((INSERT) :(A->bool)->((A->bool)->bool)->(A->bool)->bool)
                                 ((x :I->A->bool) (a :I)))
                                (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                                  (x :I->A->bool)) (B :I->bool)))))))))
                         (((real_mul :real->real->real)
                           (((real_pow :real->num->real)
                             ((real_neg :real->real)
                              ((real_of_num :num->real)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((CARD :(I->bool)->num) (EMPTY :I->bool))))
                          ((f :(A->bool)->real)
                           ((INTERS :((A->bool)->bool)->A->bool)
                            ((((INSERT) :(A->bool)->((A->bool)->bool)->(A->bool)->bool)
                              ((x :I->A->bool) (a :I)))
                             (EMPTY :(A->bool)->bool))))))))
                      (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                        (((IMAGE :((I->bool)->I->bool)->((I->bool)->bool)->(I->bool)->bool)
                          (\(B :I->bool).
                           ((((INSERT) :I->(I->bool)->I->bool) (a :I))
                            (B :I->bool))))
                         ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                          (\(v :I->bool).
                           (((?) :((I->bool)->bool)->bool)
                            (\(B :I->bool).
                             ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                (v :I->bool))
                               ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                 (B :I->bool)) (A :I->bool)))
                              (B :I->bool))))))))
                       (\(B :I->bool).
                        (((real_mul :real->real->real)
                          (((real_pow :real->num->real)
                            ((real_neg :real->real)
                             ((real_of_num :num->real)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((((+) :num->num->num)
                             ((CARD :(I->bool)->num) (B :I->bool)))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((f :(A->bool)->real)
                          ((INTERS :((A->bool)->bool)->A->bool)
                           (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x :I->A->bool)) (B :I->bool))))))))) [87]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),6,5,4,21,20,25,24,47,86;
                    ((((==>) :bool->bool->bool)
                      ((((==>) :bool->bool->bool)
                        (((!) :((I->bool)->bool)->bool)
                         (\(x :I->bool).
                          (((!) :((I->bool)->bool)->bool)
                           (\(y :I->bool).
                            ((((==>) :bool->bool->bool)
                              ((((/\) :bool->bool->bool)
                                ((((IN) :(I->bool)->((I->bool)->bool)->bool)
                                  (x :I->bool))
                                 ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                                  (\(v :I->bool).
                                   (((?) :((I->bool)->bool)->bool)
                                    (\(B :I->bool).
                                     ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                        (v :I->bool))
                                       ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                         (B :I->bool)) (A :I->bool)))
                                      (B :I->bool))))))))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :(I->bool)->((I->bool)->bool)->bool)
                                   (y :I->bool))
                                  ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                                   (\(v :I->bool).
                                    (((?) :((I->bool)->bool)->bool)
                                     (\(B :I->bool).
                                      ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                         (v :I->bool))
                                        ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                          (B :I->bool)) (A :I->bool)))
                                       (B :I->bool))))))))
                                ((((=) :(I->bool)->(I->bool)->bool)
                                  ((\(B :I->bool).
                                    ((((INSERT) :I->(I->bool)->I->bool)
                                      (a :I)) (B :I->bool)))
                                   (x :I->bool)))
                                 ((\(B :I->bool).
                                   ((((INSERT) :I->(I->bool)->I->bool)
                                     (a :I)) (B :I->bool)))
                                  (y :I->bool))))))
                             ((((=) :(I->bool)->(I->bool)->bool)
                               (x :I->bool)) (y :I->bool))))))))
                       ((((=) :real->real->bool)
                         (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                           (((IMAGE :((I->bool)->I->bool)->((I->bool)->bool)->(I->bool)->bool)
                             (\(B :I->bool).
                              ((((INSERT) :I->(I->bool)->I->bool)
                                (a :I)) (B :I->bool))))
                            ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                             (\(v :I->bool).
                              (((?) :((I->bool)->bool)->bool)
                               (\(B :I->bool).
                                ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                   (v :I->bool))
                                  ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                    (B :I->bool)) (A :I->bool)))
                                 (B :I->bool))))))))
                          (\(B :I->bool).
                           (((real_mul :real->real->real)
                             (((real_pow :real->num->real)
                               ((real_neg :real->real)
                                ((real_of_num :num->real)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))
                              ((((+) :num->num->num)
                                ((CARD :(I->bool)->num) (B :I->bool)))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((f :(A->bool)->real)
                             ((INTERS :((A->bool)->bool)->A->bool)
                              (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                                (x :I->A->bool)) (B :I->bool))))))))
                        (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                          ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                           (\(v :I->bool).
                            (((?) :((I->bool)->bool)->bool)
                             (\(B :I->bool).
                              ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                 (v :I->bool))
                                ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (A :I->bool)))
                               (B :I->bool)))))))
                         ((((o) :((I->bool)->real)->((I->bool)->I->bool)->(I->bool)->real)
                           (\(B :I->bool).
                            (((real_mul :real->real->real)
                              (((real_pow :real->num->real)
                                ((real_neg :real->real)
                                 ((real_of_num :num->real)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))
                               ((((+) :num->num->num)
                                 ((CARD :(I->bool)->num) (B :I->bool)))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((f :(A->bool)->real)
                              ((INTERS :((A->bool)->bool)->A->bool)
                               (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                                 (x :I->A->bool)) (B :I->bool)))))))
                          (\(B :I->bool).
                           ((((INSERT) :I->(I->bool)->I->bool) (a :I))
                            (B :I->bool))))))))
                     ((((=) :real->real->bool)
                       (((real_add :real->real->real)
                         ((f :(A->bool)->real)
                          ((x :I->A->bool) (a :I))))
                        (((real_sub :real->real->real)
                          (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                            ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                             (\(v :I->bool).
                              (((?) :((I->bool)->bool)->bool)
                               (\(B :I->bool).
                                ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                   (v :I->bool))
                                  ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                    (B :I->bool)) (A :I->bool)))
                                 (B :I->bool)))))))
                           (\(B :I->bool).
                            (((real_mul :real->real->real)
                              (((real_pow :real->num->real)
                                ((real_neg :real->real)
                                 ((real_of_num :num->real)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))
                               ((CARD :(I->bool)->num) (B :I->bool))))
                             ((f :(A->bool)->real)
                              ((INTERS :((A->bool)->bool)->A->bool)
                               ((((INSERT) :(A->bool)->((A->bool)->bool)->(A->bool)->bool)
                                 ((x :I->A->bool) (a :I)))
                                (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                                  (x :I->A->bool)) (B :I->bool)))))))))
                         (((real_mul :real->real->real)
                           (((real_pow :real->num->real)
                             ((real_neg :real->real)
                              ((real_of_num :num->real)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((CARD :(I->bool)->num) (EMPTY :I->bool))))
                          ((f :(A->bool)->real)
                           ((INTERS :((A->bool)->bool)->A->bool)
                            ((((INSERT) :(A->bool)->((A->bool)->bool)->(A->bool)->bool)
                              ((x :I->A->bool) (a :I)))
                             (EMPTY :(A->bool)->bool))))))))
                      (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                        (((IMAGE :((I->bool)->I->bool)->((I->bool)->bool)->(I->bool)->bool)
                          (\(B :I->bool).
                           ((((INSERT) :I->(I->bool)->I->bool) (a :I))
                            (B :I->bool))))
                         ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                          (\(v :I->bool).
                           (((?) :((I->bool)->bool)->bool)
                            (\(B :I->bool).
                             ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                (v :I->bool))
                               ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                 (B :I->bool)) (A :I->bool)))
                              (B :I->bool))))))))
                       (\(B :I->bool).
                        (((real_mul :real->real->real)
                          (((real_pow :real->num->real)
                            ((real_neg :real->real)
                             ((real_of_num :num->real)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((((+) :num->num->num)
                             ((CARD :(I->bool)->num) (B :I->bool)))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((f :(A->bool)->real)
                          ((INTERS :((A->bool)->bool)->A->bool)
                           (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x :I->A->bool)) (B :I->bool))))))))) [88]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC)),6,5,4,21,20,25,24,47,68,87;
                    ((((=) :real->real->bool)
                      (((real_add :real->real->real)
                        ((f :(A->bool)->real) ((x :I->A->bool) (a :I))))
                       (((real_sub :real->real->real)
                         (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                           ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                            (\(v :I->bool).
                             (((?) :((I->bool)->bool)->bool)
                              (\(B :I->bool).
                               ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                  (v :I->bool))
                                 ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (A :I->bool)))
                                (B :I->bool)))))))
                          (\(B :I->bool).
                           (((real_mul :real->real->real)
                             (((real_pow :real->num->real)
                               ((real_neg :real->real)
                                ((real_of_num :num->real)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))
                              ((CARD :(I->bool)->num) (B :I->bool))))
                            ((f :(A->bool)->real)
                             ((INTERS :((A->bool)->bool)->A->bool)
                              ((((INSERT) :(A->bool)->((A->bool)->bool)->(A->bool)->bool)
                                ((x :I->A->bool) (a :I)))
                               (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                                 (x :I->A->bool)) (B :I->bool)))))))))
                        (((real_mul :real->real->real)
                          (((real_pow :real->num->real)
                            ((real_neg :real->real)
                             ((real_of_num :num->real)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((CARD :(I->bool)->num) (EMPTY :I->bool))))
                         ((f :(A->bool)->real)
                          ((INTERS :((A->bool)->bool)->A->bool)
                           ((((INSERT) :(A->bool)->((A->bool)->bool)->(A->bool)->bool)
                             ((x :I->A->bool) (a :I)))
                            (EMPTY :(A->bool)->bool))))))))
                     (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                       (((IMAGE :((I->bool)->I->bool)->((I->bool)->bool)->(I->bool)->bool)
                         (\(B :I->bool).
                          ((((INSERT) :I->(I->bool)->I->bool) (a :I))
                           (B :I->bool))))
                        ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                         (\(v :I->bool).
                          (((?) :((I->bool)->bool)->bool)
                           (\(B :I->bool).
                            ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                               (v :I->bool))
                              ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                (B :I->bool)) (A :I->bool)))
                             (B :I->bool))))))))
                      (\(B :I->bool).
                       (((real_mul :real->real->real)
                         (((real_pow :real->num->real)
                           ((real_neg :real->real)
                            ((real_of_num :num->real)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((((+) :num->num->num)
                            ((CARD :(I->bool)->num) (B :I->bool)))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((f :(A->bool)->real)
                         ((INTERS :((A->bool)->bool)->A->bool)
                          (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                            (x :I->A->bool)) (B :I->bool)))))))) [89]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) SUM_IMAGE)) rand) snd)),6,5,4,21,20,25,24,47,88;
                    (real_add:real->real->real)
                    ((f:(A->bool)->real) ((x:I->A->bool) (a:I)))
                    ((real_sub:real->real->real)
                     ((sum:((I->bool)->bool)->((I->bool)->real)->real)
                      {(B:I->bool) | (B:I->bool) SUBSET (A:I->bool)}
                     (\(B:I->bool).
                          (real_mul:real->real->real)
                          ((real_pow:real->num->real)
                           ((real_neg:real->real)
                           ((real_of_num:num->real)1))
                          ((CARD:(I->bool)->num) (B:I->bool)))
                          ((f:(A->bool)->real)
                          ((INTERS:((A->bool)->bool)->A->bool)
                          ((x:I->A->bool) (a:I) INSERT
                           (IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                           (x:I->A->bool)
                           (B:I->bool))))))
                    ((real_mul:real->real->real)
                     ((real_pow:real->num->real)
                      ((real_neg:real->real)
                      ((real_of_num:num->real)1))
                     ((CARD:(I->bool)->num) {}))
                    ((f:(A->bool)->real)
                    ((INTERS:((A->bool)->bool)->A->bool)
                    {(x:I->A->bool) (a:I)})))) =
                    (sum:((I->bool)->bool)->((I->bool)->real)->real)
                    {(a:I) INSERT (B:I->bool) | (B:I->bool) SUBSET
                                                (A:I->bool)}
                    (\(B:I->bool).
                         (real_mul:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_neg:real->real)
                          ((real_of_num:num->real)1))
                         ((CARD:(I->bool)->num) (B:I->bool) + 1))
                         ((f:(A->bool)->real)
                         ((INTERS:((A->bool)->bool)->A->bool)
                         ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                          (x:I->A->bool)
                         (B:I->bool))))) [90]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [SIMPLE_IMAGE_GEN]),6,5,4,21,20,25,24,47,89;
                    ((((=) :real->real->bool)
                      (((real_add :real->real->real)
                        ((f :(A->bool)->real) ((x :I->A->bool) (a :I))))
                       ((((COND :bool->real->real->real)
                          ((((IN) :(I->bool)->((I->bool)->bool)->bool)
                            (EMPTY :I->bool))
                           ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                            (\(v :I->bool).
                             (((?) :((I->bool)->bool)->bool)
                              (\(B :I->bool).
                               ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                  (v :I->bool))
                                 ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (A :I->bool)))
                                (B :I->bool))))))))
                         (((real_sub :real->real->real)
                           (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                             ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                              (\(v :I->bool).
                               (((?) :((I->bool)->bool)->bool)
                                (\(B :I->bool).
                                 ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                    (v :I->bool))
                                   ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                     (B :I->bool)) (A :I->bool)))
                                  (B :I->bool)))))))
                            (\(B :I->bool).
                             (((real_mul :real->real->real)
                               (((real_pow :real->num->real)
                                 ((real_neg :real->real)
                                  ((real_of_num :num->real)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))
                                ((CARD :(I->bool)->num) (B :I->bool))))
                              ((f :(A->bool)->real)
                               ((INTERS :((A->bool)->bool)->A->bool)
                                (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                                  (x :I->A->bool))
                                 ((((INSERT) :I->(I->bool)->I->bool)
                                   (a :I)) (B :I->bool)))))))))
                          (((real_mul :real->real->real)
                            (((real_pow :real->num->real)
                              ((real_neg :real->real)
                               ((real_of_num :num->real)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((CARD :(I->bool)->num) (EMPTY :I->bool))))
                           ((f :(A->bool)->real)
                            ((INTERS :((A->bool)->bool)->A->bool)
                             (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                               (x :I->A->bool))
                              ((((INSERT) :I->(I->bool)->I->bool)
                                (a :I)) (EMPTY :I->bool))))))))
                        (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                          ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                           (\(v :I->bool).
                            (((?) :((I->bool)->bool)->bool)
                             (\(B :I->bool).
                              ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                 (v :I->bool))
                                ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (A :I->bool)))
                               (B :I->bool)))))))
                         (\(B :I->bool).
                          (((real_mul :real->real->real)
                            (((real_pow :real->num->real)
                              ((real_neg :real->real)
                               ((real_of_num :num->real)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((CARD :(I->bool)->num) (B :I->bool))))
                           ((f :(A->bool)->real)
                            ((INTERS :((A->bool)->bool)->A->bool)
                             (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                               (x :I->A->bool))
                              ((((INSERT) :I->(I->bool)->I->bool)
                                (a :I)) (B :I->bool)))))))))))
                     (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                       ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                        (\(v :I->bool).
                         (((?) :((I->bool)->bool)->bool)
                          (\(B :I->bool).
                           ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                              (v :I->bool))
                             ((((SUBSET) :(I->bool)->(I->bool)->bool)
                               (B :I->bool)) (A :I->bool)))
                            ((((INSERT) :I->(I->bool)->I->bool) (a :I))
                             (B :I->bool))))))))
                      (\(B :I->bool).
                       (((real_mul :real->real->real)
                         (((real_pow :real->num->real)
                           ((real_neg :real->real)
                            ((real_of_num :num->real)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((((+) :num->num->num)
                            ((CARD :(I->bool)->num) (B :I->bool)))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((f :(A->bool)->real)
                         ((INTERS :((A->bool)->bool)->A->bool)
                          (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                            (x :I->A->bool)) (B :I->bool)))))))) [91]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; EMPTY_SUBSET; IMAGE_CLAUSES]),6,5,4,21,20,25,24,47,90;
                    (real_add:real->real->real)
                    ((f:(A->bool)->real) ((x:I->A->bool) (a:I)))
                    ((sum:((I->bool)->bool)->((I->bool)->real)->real)
                     ({(B:I->bool) | (B:I->bool) SUBSET (A:I->bool)} DELETE
                      {})
                    (\(B:I->bool).
                         (real_mul:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_neg:real->real)
                          ((real_of_num:num->real)1))
                         ((CARD:(I->bool)->num) (B:I->bool)))
                         ((f:(A->bool)->real)
                         ((INTERS:((A->bool)->bool)->A->bool)
                         ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                          (x:I->A->bool)
                         ((a:I) INSERT (B:I->bool))))))) =
                    (sum:((I->bool)->bool)->((I->bool)->real)->real)
                    {(a:I) INSERT (B:I->bool) | (B:I->bool) SUBSET
                                                (A:I->bool)}
                    (\(B:I->bool).
                         (real_mul:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_neg:real->real)
                          ((real_of_num:num->real)1))
                         ((CARD:(I->bool)->num) (B:I->bool) + 1))
                         ((f:(A->bool)->real)
                         ((INTERS:((A->bool)->bool)->A->bool)
                         ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                          (x:I->A->bool)
                         (B:I->bool))))) [92]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SUM_DELETE_CASES; GSYM DELETE; FINITE_POWERSET]),6,5,4,21,20,25,24,47,91;
                    (real_add:real->real->real)
                    ((f:(A->bool)->real) ((x:I->A->bool) (a:I)))
                    ((sum:((I->bool)->bool)->((I->bool)->real)->real)
                     {(B:I->bool) | (B:I->bool) SUBSET (A:I->bool) /\
                                    ~((B:I->bool) = {})}
                    (\(B:I->bool).
                         (real_mul:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_neg:real->real)
                          ((real_of_num:num->real)1))
                         ((CARD:(I->bool)->num) (B:I->bool)))
                         ((f:(A->bool)->real)
                         ((INTERS:((A->bool)->bool)->A->bool)
                         ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                          (x:I->A->bool)
                         ((a:I) INSERT (B:I->bool))))))) =
                    (sum:((I->bool)->bool)->((I->bool)->real)->real)
                    {(a:I) INSERT (B:I->bool) | (B:I->bool) SUBSET
                                                (A:I->bool)}
                    (\(B:I->bool).
                         (real_mul:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_neg:real->real)
                          ((real_of_num:num->real)1))
                         ((CARD:(I->bool)->num) (B:I->bool) + 1))
                         ((f:(A->bool)->real)
                         ((INTERS:((A->bool)->bool)->A->bool)
                         ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                          (x:I->A->bool)
                         (B:I->bool))))) [93]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [SET_RULE (parse_term "{s | P s /\\ ~(s = e)} = {s | P s} DELETE e")]),6,5,4,21,20,25,24,47,92;
                    ((((/\) :bool->bool->bool)
                      ((((=) :real->real->bool)
                        (((real_sub :real->real->real)
                          ((f :(A->bool)->real)
                           ((x :I->A->bool) (a :I))))
                         (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                           ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                            (\(v :I->bool).
                             (((?) :((I->bool)->bool)->bool)
                              (\(B :I->bool).
                               ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                  (v :I->bool))
                                 ((((/\) :bool->bool->bool)
                                   ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                     (B :I->bool)) (A :I->bool)))
                                  (((~) :bool->bool)
                                   ((((=) :(I->bool)->(I->bool)->bool)
                                     (B :I->bool)) (EMPTY :I->bool)))))
                                (B :I->bool)))))))
                          (\(B :I->bool).
                           (((real_mul :real->real->real)
                             (((real_pow :real->num->real)
                               ((real_neg :real->real)
                                ((real_of_num :num->real)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))
                              ((((+) :num->num->num)
                                ((CARD :(I->bool)->num) (B :I->bool)))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((f :(A->bool)->real)
                             ((INTERS :((A->bool)->bool)->A->bool)
                              (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                                (\(x' :I).
                                 ((((INTER) :(A->bool)->(A->bool)->A->bool)
                                   ((x :I->A->bool) (a :I)))
                                  ((x :I->A->bool) (x' :I)))))
                               (B :I->bool)))))))))
                       (((real_add :real->real->real)
                         ((f :(A->bool)->real)
                          ((x :I->A->bool) (a :I))))
                        (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                          ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                           (\(v :I->bool).
                            (((?) :((I->bool)->bool)->bool)
                             (\(B :I->bool).
                              ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                 (v :I->bool))
                                ((((/\) :bool->bool->bool)
                                  ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                    (B :I->bool)) (A :I->bool)))
                                 (((~) :bool->bool)
                                  ((((=) :(I->bool)->(I->bool)->bool)
                                    (B :I->bool)) (EMPTY :I->bool)))))
                               (B :I->bool)))))))
                         (\(B :I->bool).
                          (((real_mul :real->real->real)
                            (((real_pow :real->num->real)
                              ((real_neg :real->real)
                               ((real_of_num :num->real)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((CARD :(I->bool)->num) (B :I->bool))))
                           ((f :(A->bool)->real)
                            ((INTERS :((A->bool)->bool)->A->bool)
                             (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                               (x :I->A->bool))
                              ((((INSERT) :I->(I->bool)->I->bool)
                                (a :I)) (B :I->bool)))))))))))
                     ((((=) :real->real->bool)
                       (((real_add :real->real->real)
                         ((f :(A->bool)->real)
                          ((x :I->A->bool) (a :I))))
                        (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                          ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                           (\(v :I->bool).
                            (((?) :((I->bool)->bool)->bool)
                             (\(B :I->bool).
                              ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                 (v :I->bool))
                                ((((/\) :bool->bool->bool)
                                  ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                    (B :I->bool)) (A :I->bool)))
                                 (((~) :bool->bool)
                                  ((((=) :(I->bool)->(I->bool)->bool)
                                    (B :I->bool)) (EMPTY :I->bool)))))
                               (B :I->bool)))))))
                         (\(B :I->bool).
                          (((real_mul :real->real->real)
                            (((real_pow :real->num->real)
                              ((real_neg :real->real)
                               ((real_of_num :num->real)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((CARD :(I->bool)->num) (B :I->bool))))
                           ((f :(A->bool)->real)
                            ((INTERS :((A->bool)->bool)->A->bool)
                             (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                               (x :I->A->bool))
                              ((((INSERT) :I->(I->bool)->I->bool)
                                (a :I)) (B :I->bool))))))))))
                      (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                        ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                         (\(v :I->bool).
                          (((?) :((I->bool)->bool)->bool)
                           (\(B :I->bool).
                            ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                               (v :I->bool))
                              ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                (B :I->bool)) (A :I->bool)))
                             ((((INSERT) :I->(I->bool)->I->bool)
                               (a :I)) (B :I->bool))))))))
                       (\(B :I->bool).
                        (((real_mul :real->real->real)
                          (((real_pow :real->num->real)
                            ((real_neg :real->real)
                             ((real_of_num :num->real)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((((+) :num->num->num)
                             ((CARD :(I->bool)->num) (B :I->bool)))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((f :(A->bool)->real)
                          ((INTERS :((A->bool)->bool)->A->bool)
                           (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x :I->A->bool)) (B :I->bool))))))))) [94]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,21,20,25,24,47,67,93;
                    ?(y:real).
                        (real_sub:real->real->real)
                        ((f:(A->bool)->real) ((x:I->A->bool) (a:I)))
                        ((sum:((I->bool)->bool)->((I->bool)->real)->real)
                         {(B:I->bool) | (B:I->bool) SUBSET (A:I->bool) /\
                                        ~((B:I->bool) = {})}
                        (\(B:I->bool).
                             (real_mul:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_neg:real->real)
                              ((real_of_num:num->real)1))
                             ((CARD:(I->bool)->num) (B:I->bool) + 1))
                             ((f:(A->bool)->real)
                             ((INTERS:((A->bool)->bool)->A->bool)
                             ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                              (\(x':I).
                                   (x:I->A->bool) (a:I) INTER
                                   (x:I->A->bool) (x':I))
                             (B:I->bool)))))) =
                        (y:real) /\
                        (y:real) =
                        (sum:((I->bool)->bool)->((I->bool)->real)->real)
                        {(a:I) INSERT (B:I->bool) | (B:I->bool) SUBSET
                                                    (A:I->bool)}
                        (\(B:I->bool).
                             (real_mul:real->real->real)
                             ((real_pow:real->num->real)
                              ((real_neg:real->real)
                              ((real_of_num:num->real)1))
                             ((CARD:(I->bool)->num) (B:I->bool) + 1))
                             ((f:(A->bool)->real)
                             ((INTERS:((A->bool)->bool)->A->bool)
                             ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                              (x:I->A->bool)
                             (B:I->bool))))) [95]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "f((x:I->(A->bool)) a) +\n              sum {B | B SUBSET A /\\ ~(B = {})}\n                  (\\B. --(&1) pow (CARD B) *\n                       f(INTERS(IMAGE x (a INSERT B))))")),6,5,4,21,20,25,24,47,94;
                    (real_sub:real->real->real)
                    ((f:(A->bool)->real) ((x:I->A->bool) (a:I)))
                    ((sum:((I->bool)->bool)->((I->bool)->real)->real)
                     {(B:I->bool) | (B:I->bool) SUBSET (A:I->bool) /\
                                    ~((B:I->bool) = {})}
                    (\(B:I->bool).
                         (real_mul:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_neg:real->real)
                          ((real_of_num:num->real)1))
                         ((CARD:(I->bool)->num) (B:I->bool) + 1))
                         ((f:(A->bool)->real)
                         ((INTERS:((A->bool)->bool)->A->bool)
                         ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                          (\(x':I).
                               (x:I->A->bool) (a:I) INTER
                               (x:I->A->bool) (x':I))
                         (B:I->bool)))))) =
                    (sum:((I->bool)->bool)->((I->bool)->real)->real)
                    {(a:I) INSERT (B:I->bool) | (B:I->bool) SUBSET
                                                (A:I->bool)}
                    (\(B:I->bool).
                         (real_mul:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_neg:real->real)
                          ((real_of_num:num->real)1))
                         ((CARD:(I->bool)->num) (B:I->bool) + 1))
                         ((f:(A->bool)->real)
                         ((INTERS:((A->bool)->bool)->A->bool)
                         ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                          (x:I->A->bool)
                         (B:I->bool))))) [96]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),6,5,4,21,20,25,24,47,95;
                    ((((=) :real->real->bool)
                      (((real_sub :real->real->real)
                        (((real_add :real->real->real)
                          ((f :(A->bool)->real)
                           ((x :I->A->bool) (a :I))))
                         (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                           ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                            (\(v :I->bool).
                             (((?) :((I->bool)->bool)->bool)
                              (\(B :I->bool).
                               ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                  (v :I->bool))
                                 ((((/\) :bool->bool->bool)
                                   ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                     (B :I->bool)) (A :I->bool)))
                                  (((~) :bool->bool)
                                   ((((=) :(I->bool)->(I->bool)->bool)
                                     (B :I->bool)) (EMPTY :I->bool)))))
                                (B :I->bool)))))))
                          (\(B :I->bool).
                           (((real_mul :real->real->real)
                             (((real_pow :real->num->real)
                               ((real_neg :real->real)
                                ((real_of_num :num->real)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))
                              ((((+) :num->num->num)
                                ((CARD :(I->bool)->num) (B :I->bool)))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((f :(A->bool)->real)
                             ((INTERS :((A->bool)->bool)->A->bool)
                              (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                                (x :I->A->bool)) (B :I->bool)))))))))
                       (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                         ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                          (\(v :I->bool).
                           (((?) :((I->bool)->bool)->bool)
                            (\(B :I->bool).
                             ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                (v :I->bool))
                               ((((/\) :bool->bool->bool)
                                 ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (A :I->bool)))
                                (((~) :bool->bool)
                                 ((((=) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (EMPTY :I->bool)))))
                              (B :I->bool)))))))
                        (\(B :I->bool).
                         (((real_mul :real->real->real)
                           (((real_pow :real->num->real)
                             ((real_neg :real->real)
                              ((real_of_num :num->real)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((((+) :num->num->num)
                              ((CARD :(I->bool)->num) (B :I->bool)))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((f :(A->bool)->real)
                           ((INTERS :((A->bool)->bool)->A->bool)
                            (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                              (\(x' :I).
                               ((((INTER) :(A->bool)->(A->bool)->A->bool)
                                 ((x :I->A->bool) (a :I)))
                                ((x :I->A->bool) (x' :I)))))
                             (B :I->bool)))))))))
                     (((real_add :real->real->real)
                       (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                         ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                          (\(v :I->bool).
                           (((?) :((I->bool)->bool)->bool)
                            (\(B :I->bool).
                             ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                (v :I->bool))
                               ((((/\) :bool->bool->bool)
                                 ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (A :I->bool)))
                                (((~) :bool->bool)
                                 ((((=) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (EMPTY :I->bool)))))
                              (B :I->bool)))))))
                        (\(B :I->bool).
                         (((real_mul :real->real->real)
                           (((real_pow :real->num->real)
                             ((real_neg :real->real)
                              ((real_of_num :num->real)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((((+) :num->num->num)
                              ((CARD :(I->bool)->num) (B :I->bool)))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((f :(A->bool)->real)
                           ((INTERS :((A->bool)->bool)->A->bool)
                            (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                              (x :I->A->bool)) (B :I->bool))))))))
                      (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                        ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                         (\(v :I->bool).
                          (((?) :((I->bool)->bool)->bool)
                           (\(B :I->bool).
                            ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                               (v :I->bool))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (A :I->bool)))
                               (((~) :bool->bool)
                                ((((=) :(I->bool)->(I->bool)->bool)
                                  ((((INSERT) :I->(I->bool)->I->bool)
                                    (a :I)) (B :I->bool)))
                                 (EMPTY :I->bool)))))
                             ((((INSERT) :I->(I->bool)->I->bool)
                               (a :I)) (B :I->bool))))))))
                       (\(B :I->bool).
                        (((real_mul :real->real->real)
                          (((real_pow :real->num->real)
                            ((real_neg :real->real)
                             ((real_of_num :num->real)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((((+) :num->num->num)
                             ((CARD :(I->bool)->num) (B :I->bool)))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((f :(A->bool)->real)
                          ((INTERS :((A->bool)->bool)->A->bool)
                           (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x :I->A->bool)) (B :I->bool))))))))) [97]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [NOT_INSERT_EMPTY;
  REAL_ARITH (parse_term "(fa + s) - fas:real = s + s' <=> fa - fas = s'")]),6,5,4,21,20,25,24,47,96;
                    ((((==>) :bool->bool->bool)
                      ((((=) :real->real->bool)
                        (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                          ((((UNION) :((I->bool)->bool)->((I->bool)->bool)->(I->bool)->bool)
                            ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                             (\(v :I->bool).
                              (((?) :((I->bool)->bool)->bool)
                               (\(B :I->bool).
                                ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                   (v :I->bool))
                                  ((((/\) :bool->bool->bool)
                                    ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                      (B :I->bool)) (A :I->bool)))
                                   (((~) :bool->bool)
                                    ((((=) :(I->bool)->(I->bool)->bool)
                                      (B :I->bool)) (EMPTY :I->bool)))))
                                 (B :I->bool)))))))
                           ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                            (\(v :I->bool).
                             (((?) :((I->bool)->bool)->bool)
                              (\(B :I->bool).
                               ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                  (v :I->bool))
                                 ((((/\) :bool->bool->bool)
                                   ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                     (B :I->bool)) (A :I->bool)))
                                  (((~) :bool->bool)
                                   ((((=) :(I->bool)->(I->bool)->bool)
                                     ((((INSERT) :I->(I->bool)->I->bool)
                                       (a :I)) (B :I->bool)))
                                    (EMPTY :I->bool)))))
                                ((((INSERT) :I->(I->bool)->I->bool)
                                  (a :I)) (B :I->bool)))))))))
                         (\(B :I->bool).
                          (((real_mul :real->real->real)
                            (((real_pow :real->num->real)
                              ((real_neg :real->real)
                               ((real_of_num :num->real)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((((+) :num->num->num)
                               ((CARD :(I->bool)->num) (B :I->bool)))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((f :(A->bool)->real)
                            ((INTERS :((A->bool)->bool)->A->bool)
                             (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                               (x :I->A->bool)) (B :I->bool))))))))
                       (((real_add :real->real->real)
                         (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                           ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                            (\(v :I->bool).
                             (((?) :((I->bool)->bool)->bool)
                              (\(B :I->bool).
                               ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                  (v :I->bool))
                                 ((((/\) :bool->bool->bool)
                                   ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                     (B :I->bool)) (A :I->bool)))
                                  (((~) :bool->bool)
                                   ((((=) :(I->bool)->(I->bool)->bool)
                                     (B :I->bool)) (EMPTY :I->bool)))))
                                (B :I->bool)))))))
                          (\(B :I->bool).
                           (((real_mul :real->real->real)
                             (((real_pow :real->num->real)
                               ((real_neg :real->real)
                                ((real_of_num :num->real)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))
                              ((((+) :num->num->num)
                                ((CARD :(I->bool)->num) (B :I->bool)))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((f :(A->bool)->real)
                             ((INTERS :((A->bool)->bool)->A->bool)
                              (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                                (x :I->A->bool)) (B :I->bool))))))))
                        (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                          ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                           (\(v :I->bool).
                            (((?) :((I->bool)->bool)->bool)
                             (\(B :I->bool).
                              ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                 (v :I->bool))
                                ((((/\) :bool->bool->bool)
                                  ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                    (B :I->bool)) (A :I->bool)))
                                 (((~) :bool->bool)
                                  ((((=) :(I->bool)->(I->bool)->bool)
                                    ((((INSERT) :I->(I->bool)->I->bool)
                                      (a :I)) (B :I->bool)))
                                   (EMPTY :I->bool)))))
                               ((((INSERT) :I->(I->bool)->I->bool)
                                 (a :I)) (B :I->bool))))))))
                         (\(B :I->bool).
                          (((real_mul :real->real->real)
                            (((real_pow :real->num->real)
                              ((real_neg :real->real)
                               ((real_of_num :num->real)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((((+) :num->num->num)
                               ((CARD :(I->bool)->num) (B :I->bool)))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((f :(A->bool)->real)
                            ((INTERS :((A->bool)->bool)->A->bool)
                             (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                               (x :I->A->bool)) (B :I->bool))))))))))
                     ((((=) :real->real->bool)
                       (((real_sub :real->real->real)
                         (((real_add :real->real->real)
                           ((f :(A->bool)->real)
                            ((x :I->A->bool) (a :I))))
                          (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                            ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                             (\(v :I->bool).
                              (((?) :((I->bool)->bool)->bool)
                               (\(B :I->bool).
                                ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                   (v :I->bool))
                                  ((((/\) :bool->bool->bool)
                                    ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                      (B :I->bool)) (A :I->bool)))
                                   (((~) :bool->bool)
                                    ((((=) :(I->bool)->(I->bool)->bool)
                                      (B :I->bool)) (EMPTY :I->bool)))))
                                 (B :I->bool)))))))
                           (\(B :I->bool).
                            (((real_mul :real->real->real)
                              (((real_pow :real->num->real)
                                ((real_neg :real->real)
                                 ((real_of_num :num->real)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))
                               ((((+) :num->num->num)
                                 ((CARD :(I->bool)->num) (B :I->bool)))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((f :(A->bool)->real)
                              ((INTERS :((A->bool)->bool)->A->bool)
                               (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                                 (x :I->A->bool)) (B :I->bool)))))))))
                        (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                          ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                           (\(v :I->bool).
                            (((?) :((I->bool)->bool)->bool)
                             (\(B :I->bool).
                              ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                 (v :I->bool))
                                ((((/\) :bool->bool->bool)
                                  ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                    (B :I->bool)) (A :I->bool)))
                                 (((~) :bool->bool)
                                  ((((=) :(I->bool)->(I->bool)->bool)
                                    (B :I->bool)) (EMPTY :I->bool)))))
                               (B :I->bool)))))))
                         (\(B :I->bool).
                          (((real_mul :real->real->real)
                            (((real_pow :real->num->real)
                              ((real_neg :real->real)
                               ((real_of_num :num->real)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((((+) :num->num->num)
                               ((CARD :(I->bool)->num) (B :I->bool)))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((f :(A->bool)->real)
                            ((INTERS :((A->bool)->bool)->A->bool)
                             (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                               (\(x' :I).
                                ((((INTER) :(A->bool)->(A->bool)->A->bool)
                                  ((x :I->A->bool) (a :I)))
                                 ((x :I->A->bool) (x' :I)))))
                              (B :I->bool)))))))))
                      (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                        ((((UNION) :((I->bool)->bool)->((I->bool)->bool)->(I->bool)->bool)
                          ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                           (\(v :I->bool).
                            (((?) :((I->bool)->bool)->bool)
                             (\(B :I->bool).
                              ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                 (v :I->bool))
                                ((((/\) :bool->bool->bool)
                                  ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                    (B :I->bool)) (A :I->bool)))
                                 (((~) :bool->bool)
                                  ((((=) :(I->bool)->(I->bool)->bool)
                                    (B :I->bool)) (EMPTY :I->bool)))))
                               (B :I->bool)))))))
                         ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                          (\(v :I->bool).
                           (((?) :((I->bool)->bool)->bool)
                            (\(B :I->bool).
                             ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                (v :I->bool))
                               ((((/\) :bool->bool->bool)
                                 ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (A :I->bool)))
                                (((~) :bool->bool)
                                 ((((=) :(I->bool)->(I->bool)->bool)
                                   ((((INSERT) :I->(I->bool)->I->bool)
                                     (a :I)) (B :I->bool)))
                                  (EMPTY :I->bool)))))
                              ((((INSERT) :I->(I->bool)->I->bool)
                                (a :I)) (B :I->bool)))))))))
                       (\(B :I->bool).
                        (((real_mul :real->real->real)
                          (((real_pow :real->num->real)
                            ((real_neg :real->real)
                             ((real_of_num :num->real)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((((+) :num->num->num)
                             ((CARD :(I->bool)->num) (B :I->bool)))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((f :(A->bool)->real)
                          ((INTERS :((A->bool)->bool)->A->bool)
                           (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x :I->A->bool)) (B :I->bool))))))))) [98]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),6,5,4,21,20,25,24,47,97;
                    ((((==>) :bool->bool->bool)
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((FINITE :((I->bool)->bool)->bool)
                           ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                            (\(v :I->bool).
                             (((?) :((I->bool)->bool)->bool)
                              (\(B :I->bool).
                               ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                  (v :I->bool))
                                 ((((/\) :bool->bool->bool)
                                   ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                     (B :I->bool)) (A :I->bool)))
                                  (((~) :bool->bool)
                                   ((((=) :(I->bool)->(I->bool)->bool)
                                     (B :I->bool)) (EMPTY :I->bool)))))
                                (B :I->bool))))))))
                         ((((/\) :bool->bool->bool)
                           ((FINITE :((I->bool)->bool)->bool)
                            ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                             (\(v :I->bool).
                              (((?) :((I->bool)->bool)->bool)
                               (\(B :I->bool).
                                ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                   (v :I->bool))
                                  ((((/\) :bool->bool->bool)
                                    ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                      (B :I->bool)) (A :I->bool)))
                                   (((~) :bool->bool)
                                    ((((=) :(I->bool)->(I->bool)->bool)
                                      ((((INSERT) :I->(I->bool)->I->bool)
                                        (a :I)) (B :I->bool)))
                                     (EMPTY :I->bool)))))
                                 ((((INSERT) :I->(I->bool)->I->bool)
                                   (a :I)) (B :I->bool)))))))))
                          (((DISJOINT :((I->bool)->bool)->((I->bool)->bool)->bool)
                            ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                             (\(v :I->bool).
                              (((?) :((I->bool)->bool)->bool)
                               (\(B :I->bool).
                                ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                   (v :I->bool))
                                  ((((/\) :bool->bool->bool)
                                    ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                      (B :I->bool)) (A :I->bool)))
                                   (((~) :bool->bool)
                                    ((((=) :(I->bool)->(I->bool)->bool)
                                      (B :I->bool)) (EMPTY :I->bool)))))
                                 (B :I->bool)))))))
                           ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                            (\(v :I->bool).
                             (((?) :((I->bool)->bool)->bool)
                              (\(B :I->bool).
                               ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                  (v :I->bool))
                                 ((((/\) :bool->bool->bool)
                                   ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                     (B :I->bool)) (A :I->bool)))
                                  (((~) :bool->bool)
                                   ((((=) :(I->bool)->(I->bool)->bool)
                                     ((((INSERT) :I->(I->bool)->I->bool)
                                       (a :I)) (B :I->bool)))
                                    (EMPTY :I->bool)))))
                                ((((INSERT) :I->(I->bool)->I->bool)
                                  (a :I)) (B :I->bool)))))))))))
                       ((((=) :real->real->bool)
                         (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                           ((((UNION) :((I->bool)->bool)->((I->bool)->bool)->(I->bool)->bool)
                             ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                              (\(v :I->bool).
                               (((?) :((I->bool)->bool)->bool)
                                (\(B :I->bool).
                                 ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                    (v :I->bool))
                                   ((((/\) :bool->bool->bool)
                                     ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                       (B :I->bool)) (A :I->bool)))
                                    (((~) :bool->bool)
                                     ((((=) :(I->bool)->(I->bool)->bool)
                                       (B :I->bool)) (EMPTY :I->bool)))))
                                  (B :I->bool)))))))
                            ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                             (\(v :I->bool).
                              (((?) :((I->bool)->bool)->bool)
                               (\(B :I->bool).
                                ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                   (v :I->bool))
                                  ((((/\) :bool->bool->bool)
                                    ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                      (B :I->bool)) (A :I->bool)))
                                   (((~) :bool->bool)
                                    ((((=) :(I->bool)->(I->bool)->bool)
                                      ((((INSERT) :I->(I->bool)->I->bool)
                                        (a :I)) (B :I->bool)))
                                     (EMPTY :I->bool)))))
                                 ((((INSERT) :I->(I->bool)->I->bool)
                                   (a :I)) (B :I->bool)))))))))
                          (\(B :I->bool).
                           (((real_mul :real->real->real)
                             (((real_pow :real->num->real)
                               ((real_neg :real->real)
                                ((real_of_num :num->real)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))
                              ((((+) :num->num->num)
                                ((CARD :(I->bool)->num) (B :I->bool)))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((f :(A->bool)->real)
                             ((INTERS :((A->bool)->bool)->A->bool)
                              (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                                (x :I->A->bool)) (B :I->bool))))))))
                        (((real_add :real->real->real)
                          (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                            ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                             (\(v :I->bool).
                              (((?) :((I->bool)->bool)->bool)
                               (\(B :I->bool).
                                ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                   (v :I->bool))
                                  ((((/\) :bool->bool->bool)
                                    ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                      (B :I->bool)) (A :I->bool)))
                                   (((~) :bool->bool)
                                    ((((=) :(I->bool)->(I->bool)->bool)
                                      (B :I->bool)) (EMPTY :I->bool)))))
                                 (B :I->bool)))))))
                           (\(B :I->bool).
                            (((real_mul :real->real->real)
                              (((real_pow :real->num->real)
                                ((real_neg :real->real)
                                 ((real_of_num :num->real)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))
                               ((((+) :num->num->num)
                                 ((CARD :(I->bool)->num) (B :I->bool)))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((f :(A->bool)->real)
                              ((INTERS :((A->bool)->bool)->A->bool)
                               (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                                 (x :I->A->bool)) (B :I->bool))))))))
                         (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                           ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                            (\(v :I->bool).
                             (((?) :((I->bool)->bool)->bool)
                              (\(B :I->bool).
                               ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                  (v :I->bool))
                                 ((((/\) :bool->bool->bool)
                                   ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                     (B :I->bool)) (A :I->bool)))
                                  (((~) :bool->bool)
                                   ((((=) :(I->bool)->(I->bool)->bool)
                                     ((((INSERT) :I->(I->bool)->I->bool)
                                       (a :I)) (B :I->bool)))
                                    (EMPTY :I->bool)))))
                                ((((INSERT) :I->(I->bool)->I->bool)
                                  (a :I)) (B :I->bool))))))))
                          (\(B :I->bool).
                           (((real_mul :real->real->real)
                             (((real_pow :real->num->real)
                               ((real_neg :real->real)
                                ((real_of_num :num->real)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))
                              ((((+) :num->num->num)
                                ((CARD :(I->bool)->num) (B :I->bool)))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((f :(A->bool)->real)
                             ((INTERS :((A->bool)->bool)->A->bool)
                              (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                                (x :I->A->bool)) (B :I->bool)))))))))))
                     ((((=) :real->real->bool)
                       (((real_sub :real->real->real)
                         (((real_add :real->real->real)
                           ((f :(A->bool)->real)
                            ((x :I->A->bool) (a :I))))
                          (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                            ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                             (\(v :I->bool).
                              (((?) :((I->bool)->bool)->bool)
                               (\(B :I->bool).
                                ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                   (v :I->bool))
                                  ((((/\) :bool->bool->bool)
                                    ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                      (B :I->bool)) (A :I->bool)))
                                   (((~) :bool->bool)
                                    ((((=) :(I->bool)->(I->bool)->bool)
                                      (B :I->bool)) (EMPTY :I->bool)))))
                                 (B :I->bool)))))))
                           (\(B :I->bool).
                            (((real_mul :real->real->real)
                              (((real_pow :real->num->real)
                                ((real_neg :real->real)
                                 ((real_of_num :num->real)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))
                               ((((+) :num->num->num)
                                 ((CARD :(I->bool)->num) (B :I->bool)))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((f :(A->bool)->real)
                              ((INTERS :((A->bool)->bool)->A->bool)
                               (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                                 (x :I->A->bool)) (B :I->bool)))))))))
                        (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                          ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                           (\(v :I->bool).
                            (((?) :((I->bool)->bool)->bool)
                             (\(B :I->bool).
                              ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                 (v :I->bool))
                                ((((/\) :bool->bool->bool)
                                  ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                    (B :I->bool)) (A :I->bool)))
                                 (((~) :bool->bool)
                                  ((((=) :(I->bool)->(I->bool)->bool)
                                    (B :I->bool)) (EMPTY :I->bool)))))
                               (B :I->bool)))))))
                         (\(B :I->bool).
                          (((real_mul :real->real->real)
                            (((real_pow :real->num->real)
                              ((real_neg :real->real)
                               ((real_of_num :num->real)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             ((((+) :num->num->num)
                               ((CARD :(I->bool)->num) (B :I->bool)))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((f :(A->bool)->real)
                            ((INTERS :((A->bool)->bool)->A->bool)
                             (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                               (\(x' :I).
                                ((((INTER) :(A->bool)->(A->bool)->A->bool)
                                  ((x :I->A->bool) (a :I)))
                                 ((x :I->A->bool) (x' :I)))))
                              (B :I->bool)))))))))
                      (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                        ((((UNION) :((I->bool)->bool)->((I->bool)->bool)->(I->bool)->bool)
                          ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                           (\(v :I->bool).
                            (((?) :((I->bool)->bool)->bool)
                             (\(B :I->bool).
                              ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                 (v :I->bool))
                                ((((/\) :bool->bool->bool)
                                  ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                    (B :I->bool)) (A :I->bool)))
                                 (((~) :bool->bool)
                                  ((((=) :(I->bool)->(I->bool)->bool)
                                    (B :I->bool)) (EMPTY :I->bool)))))
                               (B :I->bool)))))))
                         ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                          (\(v :I->bool).
                           (((?) :((I->bool)->bool)->bool)
                            (\(B :I->bool).
                             ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                (v :I->bool))
                               ((((/\) :bool->bool->bool)
                                 ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (A :I->bool)))
                                (((~) :bool->bool)
                                 ((((=) :(I->bool)->(I->bool)->bool)
                                   ((((INSERT) :I->(I->bool)->I->bool)
                                     (a :I)) (B :I->bool)))
                                  (EMPTY :I->bool)))))
                              ((((INSERT) :I->(I->bool)->I->bool)
                                (a :I)) (B :I->bool)))))))))
                       (\(B :I->bool).
                        (((real_mul :real->real->real)
                          (((real_pow :real->num->real)
                            ((real_neg :real->real)
                             ((real_of_num :num->real)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((((+) :num->num->num)
                             ((CARD :(I->bool)->num) (B :I->bool)))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((f :(A->bool)->real)
                          ((INTERS :((A->bool)->bool)->A->bool)
                           (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x :I->A->bool)) (B :I->bool))))))))) [99]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),6,5,4,21,20,25,24,47,54,98;
                    ((((=) :real->real->bool)
                      (((real_sub :real->real->real)
                        (((real_add :real->real->real)
                          ((f :(A->bool)->real)
                           ((x :I->A->bool) (a :I))))
                         (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                           ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                            (\(v :I->bool).
                             (((?) :((I->bool)->bool)->bool)
                              (\(B :I->bool).
                               ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                  (v :I->bool))
                                 ((((/\) :bool->bool->bool)
                                   ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                     (B :I->bool)) (A :I->bool)))
                                  (((~) :bool->bool)
                                   ((((=) :(I->bool)->(I->bool)->bool)
                                     (B :I->bool)) (EMPTY :I->bool)))))
                                (B :I->bool)))))))
                          (\(B :I->bool).
                           (((real_mul :real->real->real)
                             (((real_pow :real->num->real)
                               ((real_neg :real->real)
                                ((real_of_num :num->real)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))
                              ((((+) :num->num->num)
                                ((CARD :(I->bool)->num) (B :I->bool)))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((f :(A->bool)->real)
                             ((INTERS :((A->bool)->bool)->A->bool)
                              (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                                (x :I->A->bool)) (B :I->bool)))))))))
                       (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                         ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                          (\(v :I->bool).
                           (((?) :((I->bool)->bool)->bool)
                            (\(B :I->bool).
                             ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                (v :I->bool))
                               ((((/\) :bool->bool->bool)
                                 ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (A :I->bool)))
                                (((~) :bool->bool)
                                 ((((=) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (EMPTY :I->bool)))))
                              (B :I->bool)))))))
                        (\(B :I->bool).
                         (((real_mul :real->real->real)
                           (((real_pow :real->num->real)
                             ((real_neg :real->real)
                              ((real_of_num :num->real)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((((+) :num->num->num)
                              ((CARD :(I->bool)->num) (B :I->bool)))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((f :(A->bool)->real)
                           ((INTERS :((A->bool)->bool)->A->bool)
                            (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                              (\(x' :I).
                               ((((INTER) :(A->bool)->(A->bool)->A->bool)
                                 ((x :I->A->bool) (a :I)))
                                ((x :I->A->bool) (x' :I)))))
                             (B :I->bool)))))))))
                     (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                       ((((UNION) :((I->bool)->bool)->((I->bool)->bool)->(I->bool)->bool)
                         ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                          (\(v :I->bool).
                           (((?) :((I->bool)->bool)->bool)
                            (\(B :I->bool).
                             ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                (v :I->bool))
                               ((((/\) :bool->bool->bool)
                                 ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (A :I->bool)))
                                (((~) :bool->bool)
                                 ((((=) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (EMPTY :I->bool)))))
                              (B :I->bool)))))))
                        ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                         (\(v :I->bool).
                          (((?) :((I->bool)->bool)->bool)
                           (\(B :I->bool).
                            ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                               (v :I->bool))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (A :I->bool)))
                               (((~) :bool->bool)
                                ((((=) :(I->bool)->(I->bool)->bool)
                                  ((((INSERT) :I->(I->bool)->I->bool)
                                    (a :I)) (B :I->bool)))
                                 (EMPTY :I->bool)))))
                             ((((INSERT) :I->(I->bool)->I->bool)
                               (a :I)) (B :I->bool)))))))))
                      (\(B :I->bool).
                       (((real_mul :real->real->real)
                         (((real_pow :real->num->real)
                           ((real_neg :real->real)
                            ((real_of_num :num->real)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((((+) :num->num->num)
                            ((CARD :(I->bool)->num) (B :I->bool)))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((f :(A->bool)->real)
                         ((INTERS :((A->bool)->bool)->A->bool)
                          (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                            (x :I->A->bool)) (B :I->bool)))))))) [100]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (W ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) SUM_UNION)) rand) snd)),6,5,4,21,20,25,24,47,99;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term\n        \"{t | t SUBSET (a INSERT s) /\\\\ P t} =\\n     {t | t SUBSET s /\\\\ P t} UNION\\n     {a INSERT t |t| t SUBSET s /\\\\ P(a INSERT t)}\"),\n      (then_\n         (then_\n            (then_ (REWRITE_TAC [SUBSET_INSERT_EXISTS])\n               (GEN_REWRITE_TAC I [EXTENSION]))\n            (REWRITE_TAC [IN_ELIM_THM; IN_UNION])) (MESON_TAC []))) in\nREWRITE_TAC [lemma]"),6,5,4,21,20,25,24,47,100;
                  ((((=) :real->real->bool)
                    (((real_sub :real->real->real)
                      (((real_add :real->real->real)
                        ((f :(A->bool)->real) ((x :I->A->bool) (a :I))))
                       (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                         ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                          (\(v :I->bool).
                           (((?) :((I->bool)->bool)->bool)
                            (\(B :I->bool).
                             ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                (v :I->bool))
                               ((((/\) :bool->bool->bool)
                                 ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (A :I->bool)))
                                (((~) :bool->bool)
                                 ((((=) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (EMPTY :I->bool)))))
                              (B :I->bool)))))))
                        (\(B :I->bool).
                         (((real_mul :real->real->real)
                           (((real_pow :real->num->real)
                             ((real_neg :real->real)
                              ((real_of_num :num->real)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((((+) :num->num->num)
                              ((CARD :(I->bool)->num) (B :I->bool)))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((f :(A->bool)->real)
                           ((INTERS :((A->bool)->bool)->A->bool)
                            (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                              (x :I->A->bool)) (B :I->bool)))))))))
                     (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                       ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                        (\(v :I->bool).
                         (((?) :((I->bool)->bool)->bool)
                          (\(B :I->bool).
                           ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                              (v :I->bool))
                             ((((/\) :bool->bool->bool)
                               ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                 (B :I->bool)) (A :I->bool)))
                              (((~) :bool->bool)
                               ((((=) :(I->bool)->(I->bool)->bool)
                                 (B :I->bool)) (EMPTY :I->bool)))))
                            (B :I->bool)))))))
                      (\(B :I->bool).
                       (((real_mul :real->real->real)
                         (((real_pow :real->num->real)
                           ((real_neg :real->real)
                            ((real_of_num :num->real)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((((+) :num->num->num)
                            ((CARD :(I->bool)->num) (B :I->bool)))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((f :(A->bool)->real)
                         ((INTERS :((A->bool)->bool)->A->bool)
                          (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                            (\(x' :I).
                             ((((INTER) :(A->bool)->(A->bool)->A->bool)
                               ((x :I->A->bool) (a :I)))
                              ((x :I->A->bool) (x' :I)))))
                           (B :I->bool)))))))))
                   (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                     ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                      (\(v :I->bool).
                       (((?) :((I->bool)->bool)->bool)
                        (\(B :I->bool).
                         ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                            (v :I->bool))
                           ((((/\) :bool->bool->bool)
                             ((((SUBSET) :(I->bool)->(I->bool)->bool)
                               (B :I->bool))
                              ((((INSERT) :I->(I->bool)->I->bool)
                                (a :I)) (A :I->bool))))
                            (((~) :bool->bool)
                             ((((=) :(I->bool)->(I->bool)->bool)
                               (B :I->bool)) (EMPTY :I->bool)))))
                          (B :I->bool)))))))
                    (\(B :I->bool).
                     (((real_mul :real->real->real)
                       (((real_pow :real->num->real)
                         ((real_neg :real->real)
                          ((real_of_num :num->real)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((((+) :num->num->num)
                          ((CARD :(I->bool)->num) (B :I->bool)))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))))
                      ((f :(A->bool)->real)
                       ((INTERS :((A->bool)->bool)->A->bool)
                        (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                          (x :I->A->bool)) (B :I->bool)))))))) [101]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (GEN_REWRITE_RULE I [HAS_SIZE]))),6,5,4,21,20,25,24,46;
                  ((((==>) :bool->bool->bool)
                    ((((=) :real->real->bool)
                      ((f :(A->bool)->real)
                       ((UNIONS :((A->bool)->bool)->A->bool)
                        (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                          (x :I->A->bool)) (A :I->bool)))))
                     (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                       ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                        (\(v :I->bool).
                         (((?) :((I->bool)->bool)->bool)
                          (\(B :I->bool).
                           ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                              (v :I->bool))
                             ((((/\) :bool->bool->bool)
                               ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                 (B :I->bool)) (A :I->bool)))
                              (((~) :bool->bool)
                               ((((=) :(I->bool)->(I->bool)->bool)
                                 (B :I->bool)) (EMPTY :I->bool)))))
                            (B :I->bool)))))))
                      (\(B :I->bool).
                       (((real_mul :real->real->real)
                         (((real_pow :real->num->real)
                           ((real_neg :real->real)
                            ((real_of_num :num->real)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((((+) :num->num->num)
                            ((CARD :(I->bool)->num) (B :I->bool)))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((f :(A->bool)->real)
                         ((INTERS :((A->bool)->bool)->A->bool)
                          (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                            (x :I->A->bool)) (B :I->bool)))))))))
                   ((((==>) :bool->bool->bool)
                     ((((=) :real->real->bool)
                       ((f :(A->bool)->real)
                        ((UNIONS :((A->bool)->bool)->A->bool)
                         (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                           (\(s :I).
                            ((((INTER) :(A->bool)->(A->bool)->A->bool)
                              ((x :I->A->bool) (a :I)))
                             ((x :I->A->bool) (s :I))))) (A :I->bool)))))
                      (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                        ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                         (\(v :I->bool).
                          (((?) :((I->bool)->bool)->bool)
                           (\(B :I->bool).
                            ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                               (v :I->bool))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (A :I->bool)))
                               (((~) :bool->bool)
                                ((((=) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (EMPTY :I->bool)))))
                             (B :I->bool)))))))
                       (\(B :I->bool).
                        (((real_mul :real->real->real)
                          (((real_pow :real->num->real)
                            ((real_neg :real->real)
                             ((real_of_num :num->real)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((((+) :num->num->num)
                             ((CARD :(I->bool)->num) (B :I->bool)))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((f :(A->bool)->real)
                          ((INTERS :((A->bool)->bool)->A->bool)
                           (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (\(s :I).
                              ((((INTER) :(A->bool)->(A->bool)->A->bool)
                                ((x :I->A->bool) (a :I)))
                               ((x :I->A->bool) (s :I)))))
                            (B :I->bool)))))))))
                    ((((=) :real->real->bool)
                      (((real_sub :real->real->real)
                        (((real_add :real->real->real)
                          ((f :(A->bool)->real)
                           ((x :I->A->bool) (a :I))))
                         (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                           ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                            (\(v :I->bool).
                             (((?) :((I->bool)->bool)->bool)
                              (\(B :I->bool).
                               ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                  (v :I->bool))
                                 ((((/\) :bool->bool->bool)
                                   ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                     (B :I->bool)) (A :I->bool)))
                                  (((~) :bool->bool)
                                   ((((=) :(I->bool)->(I->bool)->bool)
                                     (B :I->bool)) (EMPTY :I->bool)))))
                                (B :I->bool)))))))
                          (\(B :I->bool).
                           (((real_mul :real->real->real)
                             (((real_pow :real->num->real)
                               ((real_neg :real->real)
                                ((real_of_num :num->real)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))
                              ((((+) :num->num->num)
                                ((CARD :(I->bool)->num) (B :I->bool)))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((f :(A->bool)->real)
                             ((INTERS :((A->bool)->bool)->A->bool)
                              (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                                (x :I->A->bool)) (B :I->bool)))))))))
                       (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                         ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                          (\(v :I->bool).
                           (((?) :((I->bool)->bool)->bool)
                            (\(B :I->bool).
                             ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                (v :I->bool))
                               ((((/\) :bool->bool->bool)
                                 ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (A :I->bool)))
                                (((~) :bool->bool)
                                 ((((=) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (EMPTY :I->bool)))))
                              (B :I->bool)))))))
                        (\(B :I->bool).
                         (((real_mul :real->real->real)
                           (((real_pow :real->num->real)
                             ((real_neg :real->real)
                              ((real_of_num :num->real)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((((+) :num->num->num)
                              ((CARD :(I->bool)->num) (B :I->bool)))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((f :(A->bool)->real)
                           ((INTERS :((A->bool)->bool)->A->bool)
                            (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                              (\(x' :I).
                               ((((INTER) :(A->bool)->(A->bool)->A->bool)
                                 ((x :I->A->bool) (a :I)))
                                ((x :I->A->bool) (x' :I)))))
                             (B :I->bool)))))))))
                     (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                       ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                        (\(v :I->bool).
                         (((?) :((I->bool)->bool)->bool)
                          (\(B :I->bool).
                           ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                              (v :I->bool))
                             ((((/\) :bool->bool->bool)
                               ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                 (B :I->bool))
                                ((((INSERT) :I->(I->bool)->I->bool)
                                  (a :I)) (A :I->bool))))
                              (((~) :bool->bool)
                               ((((=) :(I->bool)->(I->bool)->bool)
                                 (B :I->bool)) (EMPTY :I->bool)))))
                            (B :I->bool)))))))
                      (\(B :I->bool).
                       (((real_mul :real->real->real)
                         (((real_pow :real->num->real)
                           ((real_neg :real->real)
                            ((real_of_num :num->real)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((((+) :num->num->num)
                            ((CARD :(I->bool)->num) (B :I->bool)))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((f :(A->bool)->real)
                         ((INTERS :((A->bool)->bool)->A->bool)
                          (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                            (x :I->A->bool)) (B :I->bool)))))))))) [102]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (DISCH_THEN SUBST1_TAC)),6,5,4,21,20,25,24,101;
                  ((((==>) :bool->bool->bool)
                    ((((==>) :bool->bool->bool)
                      (((!) :(I->bool)->bool)
                       (\(a :I).
                        ((((==>) :bool->bool->bool)
                          ((((IN) :I->(I->bool)->bool) (a :I))
                           (A :I->bool)))
                         ((P :(A->bool)->bool)
                          ((x :I->A->bool) (a :I)))))))
                     ((((=) :real->real->bool)
                       ((f :(A->bool)->real)
                        ((UNIONS :((A->bool)->bool)->A->bool)
                         (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                           (x :I->A->bool)) (A :I->bool)))))
                      (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                        ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                         (\(v :I->bool).
                          (((?) :((I->bool)->bool)->bool)
                           (\(B :I->bool).
                            ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                               (v :I->bool))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (A :I->bool)))
                               (((~) :bool->bool)
                                ((((=) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (EMPTY :I->bool)))))
                             (B :I->bool)))))))
                       (\(B :I->bool).
                        (((real_mul :real->real->real)
                          (((real_pow :real->num->real)
                            ((real_neg :real->real)
                             ((real_of_num :num->real)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((((+) :num->num->num)
                             ((CARD :(I->bool)->num) (B :I->bool)))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((f :(A->bool)->real)
                          ((INTERS :((A->bool)->bool)->A->bool)
                           (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x :I->A->bool)) (B :I->bool))))))))))
                   ((((==>) :bool->bool->bool)
                     ((((==>) :bool->bool->bool)
                       (((!) :(I->bool)->bool)
                        (\(a' :I).
                         ((((==>) :bool->bool->bool)
                           ((((IN) :I->(I->bool)->bool) (a' :I))
                            (A :I->bool)))
                          ((P :(A->bool)->bool)
                           ((\(s :I).
                             ((((INTER) :(A->bool)->(A->bool)->A->bool)
                               ((x :I->A->bool) (a :I)))
                              ((x :I->A->bool) (s :I)))) (a' :I)))))))
                      ((((=) :real->real->bool)
                        ((f :(A->bool)->real)
                         ((UNIONS :((A->bool)->bool)->A->bool)
                          (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                            (\(s :I).
                             ((((INTER) :(A->bool)->(A->bool)->A->bool)
                               ((x :I->A->bool) (a :I)))
                              ((x :I->A->bool) (s :I))))) (A :I->bool)))))
                       (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                         ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                          (\(v :I->bool).
                           (((?) :((I->bool)->bool)->bool)
                            (\(B :I->bool).
                             ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                (v :I->bool))
                               ((((/\) :bool->bool->bool)
                                 ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (A :I->bool)))
                                (((~) :bool->bool)
                                 ((((=) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (EMPTY :I->bool)))))
                              (B :I->bool)))))))
                        (\(B :I->bool).
                         (((real_mul :real->real->real)
                           (((real_pow :real->num->real)
                             ((real_neg :real->real)
                              ((real_of_num :num->real)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((((+) :num->num->num)
                              ((CARD :(I->bool)->num) (B :I->bool)))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((f :(A->bool)->real)
                           ((INTERS :((A->bool)->bool)->A->bool)
                            (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                              (\(s :I).
                               ((((INTER) :(A->bool)->(A->bool)->A->bool)
                                 ((x :I->A->bool) (a :I)))
                                ((x :I->A->bool) (s :I)))))
                             (B :I->bool))))))))))
                    ((((=) :real->real->bool)
                      (((real_sub :real->real->real)
                        (((real_add :real->real->real)
                          ((f :(A->bool)->real)
                           ((x :I->A->bool) (a :I))))
                         ((f :(A->bool)->real)
                          ((UNIONS :((A->bool)->bool)->A->bool)
                           (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x :I->A->bool)) (A :I->bool))))))
                       ((f :(A->bool)->real)
                        ((UNIONS :((A->bool)->bool)->A->bool)
                         (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                           (\(x' :I).
                            ((((INTER) :(A->bool)->(A->bool)->A->bool)
                              ((x :I->A->bool) (a :I)))
                             ((x :I->A->bool) (x' :I))))) (A :I->bool))))))
                     (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                       ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                        (\(v :I->bool).
                         (((?) :((I->bool)->bool)->bool)
                          (\(B :I->bool).
                           ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                              (v :I->bool))
                             ((((/\) :bool->bool->bool)
                               ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                 (B :I->bool))
                                ((((INSERT) :I->(I->bool)->I->bool)
                                  (a :I)) (A :I->bool))))
                              (((~) :bool->bool)
                               ((((=) :(I->bool)->(I->bool)->bool)
                                 (B :I->bool)) (EMPTY :I->bool)))))
                            (B :I->bool)))))))
                      (\(B :I->bool).
                       (((real_mul :real->real->real)
                         (((real_pow :real->num->real)
                           ((real_neg :real->real)
                            ((real_of_num :num->real)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((((+) :num->num->num)
                            ((CARD :(I->bool)->num) (B :I->bool)))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((f :(A->bool)->real)
                         ((INTERS :((A->bool)->bool)->A->bool)
                          (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                            (x :I->A->bool)) (B :I->bool)))))))))) [103]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [])),6,5,4,21,20,25,24,102;
                  (!(x:I->A->bool).
                       (!(a:I).
                            (a:I) IN (A:I->bool)
                            ==> (P:(A->bool)->bool)
                                ((x:I->A->bool) (a:I)))
                       ==> (f:(A->bool)->real)
                           ((UNIONS:((A->bool)->bool)->A->bool)
                           ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                            (x:I->A->bool)
                           (A:I->bool))) =
                           (sum:((I->bool)->bool)->((I->bool)->real)->real)
                           {(B:I->bool) | (B:I->bool) SUBSET
                                          (A:I->bool) /\
                                          ~((B:I->bool) = {})}
                           (\(B:I->bool).
                                (real_mul:real->real->real)
                                ((real_pow:real->num->real)
                                 ((real_neg:real->real)
                                 ((real_of_num:num->real)1))
                                ((CARD:(I->bool)->num) (B:I->bool) + 1))
                                ((f:(A->bool)->real)
                                ((INTERS:((A->bool)->bool)->A->bool)
                                ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                                 (x:I->A->bool)
                                (B:I->bool))))))
                  ==> (real_sub:real->real->real)
                      ((real_add:real->real->real)
                       ((f:(A->bool)->real) ((x:I->A->bool) (a:I)))
                      ((f:(A->bool)->real)
                      ((UNIONS:((A->bool)->bool)->A->bool)
                      ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                       (x:I->A->bool)
                      (A:I->bool)))))
                      ((f:(A->bool)->real)
                      ((UNIONS:((A->bool)->bool)->A->bool)
                      ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                       (\(x':I).
                            (x:I->A->bool) (a:I) INTER
                            (x:I->A->bool) (x':I))
                      (A:I->bool)))) =
                      (sum:((I->bool)->bool)->((I->bool)->real)->real)
                      {(B:I->bool) | (B:I->bool) SUBSET
                                     (a:I) INSERT (A:I->bool) /\
                                     ~((B:I->bool) = {})}
                      (\(B:I->bool).
                           (real_mul:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_neg:real->real)
                            ((real_of_num:num->real)1))
                           ((CARD:(I->bool)->num) (B:I->bool) + 1))
                           ((f:(A->bool)->real)
                           ((INTERS:((A->bool)->bool)->A->bool)
                           ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                            (x:I->A->bool)
                           (B:I->bool))))) [104]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_
       (MP_TAC (ISPEC (parse_term "\\s. (x:I->(A->bool)) a INTER x s") th))
       (MP_TAC (ISPEC (parse_term "x:I->(A->bool)") th)))),6,5,4,21,20,25,24,103;
                  ((A:I->bool) HAS_SIZE (n:num)
                   ==> (!(x:I->A->bool).
                            (!(a:I).
                                 (a:I) IN (A:I->bool)
                                 ==> (P:(A->bool)->bool)
                                     ((x:I->A->bool) (a:I)))
                            ==> (f:(A->bool)->real)
                                ((UNIONS:((A->bool)->bool)->A->bool)
                                ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                                 (x:I->A->bool)
                                (A:I->bool))) =
                                (sum:((I->bool)->bool)->((I->bool)->real)->real)
                                {(B:I->bool) | (B:I->bool) SUBSET
                                               (A:I->bool) /\
                                               ~((B:I->bool) = {})}
                                (\(B:I->bool).
                                     (real_mul:real->real->real)
                                     ((real_pow:real->num->real)
                                      ((real_neg:real->real)
                                      ((real_of_num:num->real)1))
                                     ((CARD:(I->bool)->num) (B:I->bool) +
                                      1))
                                     ((f:(A->bool)->real)
                                     ((INTERS:((A->bool)->bool)->A->bool)
                                     ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                                      (x:I->A->bool)
                                     (B:I->bool)))))))
                  ==> (real_sub:real->real->real)
                      ((real_add:real->real->real)
                       ((f:(A->bool)->real) ((x:I->A->bool) (a:I)))
                      ((f:(A->bool)->real)
                      ((UNIONS:((A->bool)->bool)->A->bool)
                      ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                       (x:I->A->bool)
                      (A:I->bool)))))
                      ((f:(A->bool)->real)
                      ((UNIONS:((A->bool)->bool)->A->bool)
                      ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                       (\(x':I).
                            (x:I->A->bool) (a:I) INTER
                            (x:I->A->bool) (x':I))
                      (A:I->bool)))) =
                      (sum:((I->bool)->bool)->((I->bool)->real)->real)
                      {(B:I->bool) | (B:I->bool) SUBSET
                                     (a:I) INSERT (A:I->bool) /\
                                     ~((B:I->bool) = {})}
                      (\(B:I->bool).
                           (real_mul:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_neg:real->real)
                            ((real_of_num:num->real)1))
                           ((CARD:(I->bool)->num) (B:I->bool) + 1))
                           ((f:(A->bool)->real)
                           ((INTERS:((A->bool)->bool)->A->bool)
                           ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                            (x:I->A->bool)
                           (B:I->bool))))) [105]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,5,4,21,20,25,24,104;
                  (!(A:I->bool).
                       (A:I->bool) HAS_SIZE (n:num)
                       ==> (!(x:I->A->bool).
                                (!(a:I).
                                     (a:I) IN (A:I->bool)
                                     ==> (P:(A->bool)->bool)
                                         ((x:I->A->bool) (a:I)))
                                ==> (f:(A->bool)->real)
                                    ((UNIONS:((A->bool)->bool)->A->bool)
                                    ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                                     (x:I->A->bool)
                                    (A:I->bool))) =
                                    (sum:((I->bool)->bool)->((I->bool)->real)->real)
                                    {(B:I->bool) | (B:I->bool) SUBSET
                                                   (A:I->bool) /\
                                                   ~((B:I->bool) = {})}
                                    (\(B:I->bool).
                                         (real_mul:real->real->real)
                                         ((real_pow:real->num->real)
                                          ((real_neg:real->real)
                                          ((real_of_num:num->real)1))
                                         ((CARD:(I->bool)->num)
                                          (B:I->bool) +
                                          1))
                                         ((f:(A->bool)->real)
                                         ((INTERS:((A->bool)->bool)->A->bool)
                                         ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                                          (x:I->A->bool)
                                         (B:I->bool)))))))
                  ==> (real_sub:real->real->real)
                      ((real_add:real->real->real)
                       ((f:(A->bool)->real) ((x:I->A->bool) (a:I)))
                      ((f:(A->bool)->real)
                      ((UNIONS:((A->bool)->bool)->A->bool)
                      ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                       (x:I->A->bool)
                      (A:I->bool)))))
                      ((f:(A->bool)->real)
                      ((UNIONS:((A->bool)->bool)->A->bool)
                      ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                       (\(x':I).
                            (x:I->A->bool) (a:I) INTER
                            (x:I->A->bool) (x':I))
                      (A:I->bool)))) =
                      (sum:((I->bool)->bool)->((I->bool)->real)->real)
                      {(B:I->bool) | (B:I->bool) SUBSET
                                     (a:I) INSERT (A:I->bool) /\
                                     ~((B:I->bool) = {})}
                      (\(B:I->bool).
                           (real_mul:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_neg:real->real)
                            ((real_of_num:num->real)1))
                           ((CARD:(I->bool)->num) (B:I->bool) + 1))
                           ((f:(A->bool)->real)
                           ((INTERS:((A->bool)->bool)->A->bool)
                           ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                            (x:I->A->bool)
                           (B:I->bool))))) [106]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "A:I->bool")))),6,5,4,21,20,25,24,105;
                  ((n:num) < (SUC:num->num) (n:num)
                   ==> (!(A:I->bool).
                            (A:I->bool) HAS_SIZE (n:num)
                            ==> (!(x:I->A->bool).
                                     (!(a:I).
                                          (a:I) IN (A:I->bool)
                                          ==> (P:(A->bool)->bool)
                                              ((x:I->A->bool) (a:I)))
                                     ==> (f:(A->bool)->real)
                                         ((UNIONS:((A->bool)->bool)->A->bool)
                                         ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                                          (x:I->A->bool)
                                         (A:I->bool))) =
                                         (sum:((I->bool)->bool)->((I->bool)->real)->real)
                                         {(B:I->bool) | 
                                         (B:I->bool) SUBSET (A:I->bool) /\
                                         ~((B:I->bool) = {})}
                                         (\(B:I->bool).
                                              (real_mul:real->real->real)
                                              ((real_pow:real->num->real)
                                               ((real_neg:real->real)
                                               ((real_of_num:num->real)1))
                                              ((CARD:(I->bool)->num)
                                               (B:I->bool) +
                                               1))
                                              ((f:(A->bool)->real)
                                              ((INTERS:((A->bool)->bool)->A->bool)
                                              ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                                               (x:I->A->bool)
                                              (B:I->bool))))))))
                  ==> (real_sub:real->real->real)
                      ((real_add:real->real->real)
                       ((f:(A->bool)->real) ((x:I->A->bool) (a:I)))
                      ((f:(A->bool)->real)
                      ((UNIONS:((A->bool)->bool)->A->bool)
                      ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                       (x:I->A->bool)
                      (A:I->bool)))))
                      ((f:(A->bool)->real)
                      ((UNIONS:((A->bool)->bool)->A->bool)
                      ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                       (\(x':I).
                            (x:I->A->bool) (a:I) INTER
                            (x:I->A->bool) (x':I))
                      (A:I->bool)))) =
                      (sum:((I->bool)->bool)->((I->bool)->real)->real)
                      {(B:I->bool) | (B:I->bool) SUBSET
                                     (a:I) INSERT (A:I->bool) /\
                                     ~((B:I->bool) = {})}
                      (\(B:I->bool).
                           (real_mul:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_neg:real->real)
                            ((real_of_num:num->real)1))
                           ((CARD:(I->bool)->num) (B:I->bool) + 1))
                           ((f:(A->bool)->real)
                           ((INTERS:((A->bool)->bool)->A->bool)
                           ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                            (x:I->A->bool)
                           (B:I->bool))))) [107]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LT]),6,5,4,21,20,25,24,106;
                  (real_sub:real->real->real)
                  ((real_add:real->real->real)
                   ((f:(A->bool)->real) ((x:I->A->bool) (a:I)))
                  ((f:(A->bool)->real)
                  ((UNIONS:((A->bool)->bool)->A->bool)
                  ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                   (x:I->A->bool)
                  (A:I->bool)))))
                  ((f:(A->bool)->real)
                  ((UNIONS:((A->bool)->bool)->A->bool)
                  ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                   (\(x':I).
                        (x:I->A->bool) (a:I) INTER
                        (x:I->A->bool) (x':I))
                  (A:I->bool)))) =
                  (sum:((I->bool)->bool)->((I->bool)->real)->real)
                  {(B:I->bool) | (B:I->bool) SUBSET
                                 (a:I) INSERT (A:I->bool) /\
                                 ~((B:I->bool) = {})}
                  (\(B:I->bool).
                       (real_mul:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_neg:real->real)
                        ((real_of_num:num->real)1))
                       ((CARD:(I->bool)->num) (B:I->bool) + 1))
                       ((f:(A->bool)->real)
                       ((INTERS:((A->bool)->bool)->A->bool)
                       ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                        (x:I->A->bool)
                       (B:I->bool))))) [108]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "n:num")))),6,5,4,17,21,20,25,24,107;
                  (real_sub:real->real->real)
                  ((real_add:real->real->real)
                   ((f:(A->bool)->real) ((x:I->A->bool) (a:I)))
                  ((f:(A->bool)->real)
                  ((UNIONS:((A->bool)->bool)->A->bool)
                  ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                   (x:I->A->bool)
                  (A:I->bool)))))
                  ((f:(A->bool)->real)
                  ((x:I->A->bool) (a:I) INTER
                   (UNIONS:((A->bool)->bool)->A->bool)
                   ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                    (x:I->A->bool)
                   (A:I->bool)))) =
                  (sum:((I->bool)->bool)->((I->bool)->real)->real)
                  {(B:I->bool) | (B:I->bool) SUBSET
                                 (a:I) INSERT (A:I->bool) /\
                                 ~((B:I->bool) = {})}
                  (\(B:I->bool).
                       (real_mul:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_neg:real->real)
                        ((real_of_num:num->real)1))
                       ((CARD:(I->bool)->num) (B:I->bool) + 1))
                       ((f:(A->bool)->real)
                       ((INTERS:((A->bool)->bool)->A->bool)
                       ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                        (x:I->A->bool)
                       (B:I->bool))))) [109]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [INTER_UNIONS; SIMPLE_IMAGE; GSYM IMAGE_o; o_DEF]),6,5,4,17,21,20,25,24,108;
                  (f:(A->bool)->real)
                  ((x:I->A->bool) (a:I) UNION
                   (UNIONS:((A->bool)->bool)->A->bool)
                   ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                    (x:I->A->bool)
                   (A:I->bool))) =
                  (real_sub:real->real->real)
                  ((real_add:real->real->real)
                   ((f:(A->bool)->real) ((x:I->A->bool) (a:I)))
                  ((f:(A->bool)->real)
                  ((UNIONS:((A->bool)->bool)->A->bool)
                  ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                   (x:I->A->bool)
                  (A:I->bool)))))
                  ((f:(A->bool)->real)
                  ((x:I->A->bool) (a:I) INTER
                   (UNIONS:((A->bool)->bool)->A->bool)
                   ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                    (x:I->A->bool)
                   (A:I->bool)))) /\
                  (real_sub:real->real->real)
                  ((real_add:real->real->real)
                   ((f:(A->bool)->real) ((x:I->A->bool) (a:I)))
                  ((f:(A->bool)->real)
                  ((UNIONS:((A->bool)->bool)->A->bool)
                  ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                   (x:I->A->bool)
                  (A:I->bool)))))
                  ((f:(A->bool)->real)
                  ((x:I->A->bool) (a:I) INTER
                   (UNIONS:((A->bool)->bool)->A->bool)
                   ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                    (x:I->A->bool)
                   (A:I->bool)))) =
                  (sum:((I->bool)->bool)->((I->bool)->real)->real)
                  {(B:I->bool) | (B:I->bool) SUBSET
                                 (a:I) INSERT (A:I->bool) /\
                                 ~((B:I->bool) = {})}
                  (\(B:I->bool).
                       (real_mul:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_neg:real->real)
                        ((real_of_num:num->real)1))
                       ((CARD:(I->bool)->num) (B:I->bool) + 1))
                       ((f:(A->bool)->real)
                       ((INTERS:((A->bool)->bool)->A->bool)
                       ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                        (x:I->A->bool)
                       (B:I->bool))))) [110]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),6,5,4,17,21,20,25,24,45,109;
                  ?(y:real).
                      (f:(A->bool)->real)
                      ((x:I->A->bool) (a:I) UNION
                       (UNIONS:((A->bool)->bool)->A->bool)
                       ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                        (x:I->A->bool)
                       (A:I->bool))) =
                      (y:real) /\
                      (y:real) =
                      (sum:((I->bool)->bool)->((I->bool)->real)->real)
                      {(B:I->bool) | (B:I->bool) SUBSET
                                     (a:I) INSERT (A:I->bool) /\
                                     ~((B:I->bool) = {})}
                      (\(B:I->bool).
                           (real_mul:real->real->real)
                           ((real_pow:real->num->real)
                            ((real_neg:real->real)
                            ((real_of_num:num->real)1))
                           ((CARD:(I->bool)->num) (B:I->bool) + 1))
                           ((f:(A->bool)->real)
                           ((INTERS:((A->bool)->bool)->A->bool)
                           ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                            (x:I->A->bool)
                           (B:I->bool))))) [111]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term
     "(f(x a) + f(UNIONS (IMAGE (x:I->(A->bool)) A))) -\n              f(x a INTER UNIONS (IMAGE x A)):real")),6,5,4,17,21,20,25,24,110;
                  (f:(A->bool)->real)
                  ((x:I->A->bool) (a:I) UNION
                   (UNIONS:((A->bool)->bool)->A->bool)
                   ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                    (x:I->A->bool)
                   (A:I->bool))) =
                  (sum:((I->bool)->bool)->((I->bool)->real)->real)
                  {(B:I->bool) | (B:I->bool) SUBSET
                                 (a:I) INSERT (A:I->bool) /\
                                 ~((B:I->bool) = {})}
                  (\(B:I->bool).
                       (real_mul:real->real->real)
                       ((real_pow:real->num->real)
                        ((real_neg:real->real)
                        ((real_of_num:num->real)1))
                       ((CARD:(I->bool)->num) (B:I->bool) + 1))
                       ((f:(A->bool)->real)
                       ((INTERS:((A->bool)->bool)->A->bool)
                       ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                        (x:I->A->bool)
                       (B:I->bool))))) [112]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC EQ_TRANS),6,5,4,17,21,20,25,24,111;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [IMAGE_CLAUSES; UNIONS_INSERT]),6,5,4,17,21,20,25,24,112;
                (P:(A->bool)->bool) ((x:I->A->bool) (a:I)) /\
                (!(a':I).
                     (a':I) IN (A:I->bool)
                     ==> (P:(A->bool)->bool) ((x:I->A->bool) (a':I)))
                ==> (f:(A->bool)->real)
                    ((UNIONS:((A->bool)->bool)->A->bool)
                    ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                     (x:I->A->bool)
                    ((a:I) INSERT (A:I->bool)))) =
                    (sum:((I->bool)->bool)->((I->bool)->real)->real)
                    {(B:I->bool) | (B:I->bool) SUBSET
                                   (a:I) INSERT (A:I->bool) /\
                                   ~((B:I->bool) = {})}
                    (\(B:I->bool).
                         (real_mul:real->real->real)
                         ((real_pow:real->num->real)
                          ((real_neg:real->real)
                          ((real_of_num:num->real)1))
                         ((CARD:(I->bool)->num) (B:I->bool) + 1))
                         ((f:(A->bool)->real)
                         ((INTERS:((A->bool)->bool)->A->bool)
                         ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                          (x:I->A->bool)
                         (B:I->bool))))) [113]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),6,5,4,17,21,20,23;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_IN_INSERT]),6,5,4,17,21,20,113;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN SUBST1_TAC),6,5,4,17,21,20,22;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),6,5,4,17,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "A0:I->bool"; parse_term "a:I"; parse_term "A:I->bool"]),6,5,4,17,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (K ALL_TAC)),6,5,4,16;
      ((((/\) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(m :num).
            ((((==>) :bool->bool->bool)
              ((((<) :num->num->bool) (m :num))
               ((NUMERAL :num->num) (_0 :num))))
             (((!) :((I->bool)->bool)->bool)
              (\(A :I->bool).
               ((((==>) :bool->bool->bool)
                 ((((HAS_SIZE) :(I->bool)->num->bool) (A :I->bool))
                  (m :num)))
                (((!) :((I->A->bool)->bool)->bool)
                 (\(x :I->A->bool).
                  ((((==>) :bool->bool->bool)
                    (((!) :(I->bool)->bool)
                     (\(a :I).
                      ((((==>) :bool->bool->bool)
                        ((((IN) :I->(I->bool)->bool) (a :I))
                         (A :I->bool)))
                       ((P :(A->bool)->bool) ((x :I->A->bool) (a :I)))))))
                   ((((=) :real->real->bool)
                     ((f :(A->bool)->real)
                      ((UNIONS :((A->bool)->bool)->A->bool)
                       (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                         (x :I->A->bool)) (A :I->bool)))))
                    (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                      ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                       (\(v :I->bool).
                        (((?) :((I->bool)->bool)->bool)
                         (\(B :I->bool).
                          ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                             (v :I->bool))
                            ((((/\) :bool->bool->bool)
                              ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                (B :I->bool)) (A :I->bool)))
                             (((~) :bool->bool)
                              ((((=) :(I->bool)->(I->bool)->bool)
                                (B :I->bool)) (EMPTY :I->bool)))))
                           (B :I->bool)))))))
                     (\(B :I->bool).
                      (((real_mul :real->real->real)
                        (((real_pow :real->num->real)
                          ((real_neg :real->real)
                           ((real_of_num :num->real)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((((+) :num->num->num)
                           ((CARD :(I->bool)->num) (B :I->bool)))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))))
                       ((f :(A->bool)->real)
                        ((INTERS :((A->bool)->bool)->A->bool)
                         (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                           (x :I->A->bool)) (B :I->bool))))))))))))))))))
         (((!) :((I->bool)->bool)->bool)
          (\(A :I->bool).
           ((((==>) :bool->bool->bool)
             ((((=) :(I->bool)->(I->bool)->bool) (A :I->bool))
              (EMPTY :I->bool)))
            (((!) :((I->A->bool)->bool)->bool)
             (\(x :I->A->bool).
              ((((==>) :bool->bool->bool)
                (((!) :(I->bool)->bool)
                 (\(a :I).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :I->(I->bool)->bool) (a :I)) (A :I->bool)))
                   ((P :(A->bool)->bool) ((x :I->A->bool) (a :I)))))))
               ((((=) :real->real->bool)
                 ((f :(A->bool)->real)
                  ((UNIONS :((A->bool)->bool)->A->bool)
                   (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                     (x :I->A->bool)) (A :I->bool)))))
                (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                  ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                   (\(v :I->bool).
                    (((?) :((I->bool)->bool)->bool)
                     (\(B :I->bool).
                      ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                         (v :I->bool))
                        ((((/\) :bool->bool->bool)
                          ((((SUBSET) :(I->bool)->(I->bool)->bool)
                            (B :I->bool)) (A :I->bool)))
                         (((~) :bool->bool)
                          ((((=) :(I->bool)->(I->bool)->bool)
                            (B :I->bool)) (EMPTY :I->bool)))))
                       (B :I->bool)))))))
                 (\(B :I->bool).
                  (((real_mul :real->real->real)
                    (((real_pow :real->num->real)
                      ((real_neg :real->real)
                       ((real_of_num :num->real)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))))
                     ((((+) :num->num->num)
                       ((CARD :(I->bool)->num) (B :I->bool)))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((f :(A->bool)->real)
                    ((INTERS :((A->bool)->bool)->A->bool)
                     (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                       (x :I->A->bool)) (B :I->bool))))))))))))))))
       (((!) :(num->bool)->bool)
        (\(n :num).
         ((((==>) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             (((!) :(num->bool)->bool)
              (\(m :num).
               ((((==>) :bool->bool->bool)
                 ((((<) :num->num->bool) (m :num)) (n :num)))
                (((!) :((I->bool)->bool)->bool)
                 (\(A :I->bool).
                  ((((==>) :bool->bool->bool)
                    ((((HAS_SIZE) :(I->bool)->num->bool) (A :I->bool))
                     (m :num)))
                   (((!) :((I->A->bool)->bool)->bool)
                    (\(x :I->A->bool).
                     ((((==>) :bool->bool->bool)
                       (((!) :(I->bool)->bool)
                        (\(a :I).
                         ((((==>) :bool->bool->bool)
                           ((((IN) :I->(I->bool)->bool) (a :I))
                            (A :I->bool)))
                          ((P :(A->bool)->bool)
                           ((x :I->A->bool) (a :I)))))))
                      ((((=) :real->real->bool)
                        ((f :(A->bool)->real)
                         ((UNIONS :((A->bool)->bool)->A->bool)
                          (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                            (x :I->A->bool)) (A :I->bool)))))
                       (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                         ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                          (\(v :I->bool).
                           (((?) :((I->bool)->bool)->bool)
                            (\(B :I->bool).
                             ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                (v :I->bool))
                               ((((/\) :bool->bool->bool)
                                 ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (A :I->bool)))
                                (((~) :bool->bool)
                                 ((((=) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (EMPTY :I->bool)))))
                              (B :I->bool)))))))
                        (\(B :I->bool).
                         (((real_mul :real->real->real)
                           (((real_pow :real->num->real)
                             ((real_neg :real->real)
                              ((real_of_num :num->real)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((((+) :num->num->num)
                              ((CARD :(I->bool)->num) (B :I->bool)))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((f :(A->bool)->real)
                           ((INTERS :((A->bool)->bool)->A->bool)
                            (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                              (x :I->A->bool)) (B :I->bool))))))))))))))))))
            (((!) :((I->bool)->bool)->bool)
             (\(A :I->bool).
              ((((==>) :bool->bool->bool)
                ((((HAS_SIZE) :(I->bool)->num->bool) (A :I->bool))
                 (n :num)))
               (((!) :((I->A->bool)->bool)->bool)
                (\(x :I->A->bool).
                 ((((==>) :bool->bool->bool)
                   (((!) :(I->bool)->bool)
                    (\(a :I).
                     ((((==>) :bool->bool->bool)
                       ((((IN) :I->(I->bool)->bool) (a :I))
                        (A :I->bool)))
                      ((P :(A->bool)->bool) ((x :I->A->bool) (a :I)))))))
                  ((((=) :real->real->bool)
                    ((f :(A->bool)->real)
                     ((UNIONS :((A->bool)->bool)->A->bool)
                      (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                        (x :I->A->bool)) (A :I->bool)))))
                   (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                     ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                      (\(v :I->bool).
                       (((?) :((I->bool)->bool)->bool)
                        (\(B :I->bool).
                         ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                            (v :I->bool))
                           ((((/\) :bool->bool->bool)
                             ((((SUBSET) :(I->bool)->(I->bool)->bool)
                               (B :I->bool)) (A :I->bool)))
                            (((~) :bool->bool)
                             ((((=) :(I->bool)->(I->bool)->bool)
                               (B :I->bool)) (EMPTY :I->bool)))))
                          (B :I->bool)))))))
                    (\(B :I->bool).
                     (((real_mul :real->real->real)
                       (((real_pow :real->num->real)
                         ((real_neg :real->real)
                          ((real_of_num :num->real)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((((+) :num->num->num)
                          ((CARD :(I->bool)->num) (B :I->bool)))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))))
                      ((f :(A->bool)->real)
                       ((INTERS :((A->bool)->bool)->A->bool)
                        (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                          (x :I->A->bool)) (B :I->bool))))))))))))))))
          ((((==>) :bool->bool->bool)
            (((!) :(num->bool)->bool)
             (\(m :num).
              ((((==>) :bool->bool->bool)
                ((((<) :num->num->bool) (m :num))
                 ((SUC :num->num) (n :num))))
               (((!) :((I->bool)->bool)->bool)
                (\(A :I->bool).
                 ((((==>) :bool->bool->bool)
                   ((((HAS_SIZE) :(I->bool)->num->bool) (A :I->bool))
                    (m :num)))
                  (((!) :((I->A->bool)->bool)->bool)
                   (\(x :I->A->bool).
                    ((((==>) :bool->bool->bool)
                      (((!) :(I->bool)->bool)
                       (\(a :I).
                        ((((==>) :bool->bool->bool)
                          ((((IN) :I->(I->bool)->bool) (a :I))
                           (A :I->bool)))
                         ((P :(A->bool)->bool)
                          ((x :I->A->bool) (a :I)))))))
                     ((((=) :real->real->bool)
                       ((f :(A->bool)->real)
                        ((UNIONS :((A->bool)->bool)->A->bool)
                         (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                           (x :I->A->bool)) (A :I->bool)))))
                      (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                        ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                         (\(v :I->bool).
                          (((?) :((I->bool)->bool)->bool)
                           (\(B :I->bool).
                            ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                               (v :I->bool))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (A :I->bool)))
                               (((~) :bool->bool)
                                ((((=) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (EMPTY :I->bool)))))
                             (B :I->bool)))))))
                       (\(B :I->bool).
                        (((real_mul :real->real->real)
                          (((real_pow :real->num->real)
                            ((real_neg :real->real)
                             ((real_of_num :num->real)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((((+) :num->num->num)
                             ((CARD :(I->bool)->num) (B :I->bool)))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((f :(A->bool)->real)
                          ((INTERS :((A->bool)->bool)->A->bool)
                           (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x :I->A->bool)) (B :I->bool))))))))))))))))))
           (((!) :((I->bool)->bool)->bool)
            (\(A :I->bool).
             (((!) :(I->bool)->bool)
              (\(a :I).
               (((!) :((I->bool)->bool)->bool)
                (\(t :I->bool).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((HAS_SIZE) :(I->bool)->num->bool) (t :I->bool))
                      (n :num)))
                    ((((/\) :bool->bool->bool)
                      (((~) :bool->bool)
                       ((((IN) :I->(I->bool)->bool) (a :I))
                        (t :I->bool))))
                     ((((=) :(I->bool)->(I->bool)->bool) (A :I->bool))
                      ((((INSERT) :I->(I->bool)->I->bool) (a :I))
                       (t :I->bool))))))
                  (((!) :((I->A->bool)->bool)->bool)
                   (\(x :I->A->bool).
                    ((((==>) :bool->bool->bool)
                      (((!) :(I->bool)->bool)
                       (\(a :I).
                        ((((==>) :bool->bool->bool)
                          ((((IN) :I->(I->bool)->bool) (a :I))
                           (A :I->bool)))
                         ((P :(A->bool)->bool)
                          ((x :I->A->bool) (a :I)))))))
                     ((((=) :real->real->bool)
                       ((f :(A->bool)->real)
                        ((UNIONS :((A->bool)->bool)->A->bool)
                         (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                           (x :I->A->bool)) (A :I->bool)))))
                      (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                        ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                         (\(v :I->bool).
                          (((?) :((I->bool)->bool)->bool)
                           (\(B :I->bool).
                            ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                               (v :I->bool))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (A :I->bool)))
                               (((~) :bool->bool)
                                ((((=) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (EMPTY :I->bool)))))
                             (B :I->bool)))))))
                       (\(B :I->bool).
                        (((real_mul :real->real->real)
                          (((real_pow :real->num->real)
                            ((real_neg :real->real)
                             ((real_of_num :num->real)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((((+) :num->num->num)
                             ((CARD :(I->bool)->num) (B :I->bool)))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((f :(A->bool)->real)
                          ((INTERS :((A->bool)->bool)->A->bool)
                           (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x :I->A->bool)) (B :I->bool))))))))))))))))))))))) [114]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),6,5,4,14,15;
      ((((/\) :bool->bool->bool)
        ((((==>) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(m :num).
            ((((==>) :bool->bool->bool)
              ((((<) :num->num->bool) (m :num))
               ((NUMERAL :num->num) (_0 :num))))
             (((!) :((I->bool)->bool)->bool)
              (\(A :I->bool).
               ((((==>) :bool->bool->bool)
                 ((((HAS_SIZE) :(I->bool)->num->bool) (A :I->bool))
                  (m :num)))
                (((!) :((I->A->bool)->bool)->bool)
                 (\(x :I->A->bool).
                  ((((==>) :bool->bool->bool)
                    (((!) :(I->bool)->bool)
                     (\(a :I).
                      ((((==>) :bool->bool->bool)
                        ((((IN) :I->(I->bool)->bool) (a :I))
                         (A :I->bool)))
                       ((P :(A->bool)->bool) ((x :I->A->bool) (a :I)))))))
                   ((((=) :real->real->bool)
                     ((f :(A->bool)->real)
                      ((UNIONS :((A->bool)->bool)->A->bool)
                       (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                         (x :I->A->bool)) (A :I->bool)))))
                    (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                      ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                       (\(v :I->bool).
                        (((?) :((I->bool)->bool)->bool)
                         (\(B :I->bool).
                          ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                             (v :I->bool))
                            ((((/\) :bool->bool->bool)
                              ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                (B :I->bool)) (A :I->bool)))
                             (((~) :bool->bool)
                              ((((=) :(I->bool)->(I->bool)->bool)
                                (B :I->bool)) (EMPTY :I->bool)))))
                           (B :I->bool)))))))
                     (\(B :I->bool).
                      (((real_mul :real->real->real)
                        (((real_pow :real->num->real)
                          ((real_neg :real->real)
                           ((real_of_num :num->real)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((((+) :num->num->num)
                           ((CARD :(I->bool)->num) (B :I->bool)))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))))
                       ((f :(A->bool)->real)
                        ((INTERS :((A->bool)->bool)->A->bool)
                         (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                           (x :I->A->bool)) (B :I->bool))))))))))))))))))
         (((!) :((I->bool)->bool)->bool)
          (\(A :I->bool).
           ((((==>) :bool->bool->bool)
             ((((HAS_SIZE) :(I->bool)->num->bool) (A :I->bool))
              ((NUMERAL :num->num) (_0 :num))))
            (((!) :((I->A->bool)->bool)->bool)
             (\(x :I->A->bool).
              ((((==>) :bool->bool->bool)
                (((!) :(I->bool)->bool)
                 (\(a :I).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :I->(I->bool)->bool) (a :I)) (A :I->bool)))
                   ((P :(A->bool)->bool) ((x :I->A->bool) (a :I)))))))
               ((((=) :real->real->bool)
                 ((f :(A->bool)->real)
                  ((UNIONS :((A->bool)->bool)->A->bool)
                   (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                     (x :I->A->bool)) (A :I->bool)))))
                (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                  ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                   (\(v :I->bool).
                    (((?) :((I->bool)->bool)->bool)
                     (\(B :I->bool).
                      ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                         (v :I->bool))
                        ((((/\) :bool->bool->bool)
                          ((((SUBSET) :(I->bool)->(I->bool)->bool)
                            (B :I->bool)) (A :I->bool)))
                         (((~) :bool->bool)
                          ((((=) :(I->bool)->(I->bool)->bool)
                            (B :I->bool)) (EMPTY :I->bool)))))
                       (B :I->bool)))))))
                 (\(B :I->bool).
                  (((real_mul :real->real->real)
                    (((real_pow :real->num->real)
                      ((real_neg :real->real)
                       ((real_of_num :num->real)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))))
                     ((((+) :num->num->num)
                       ((CARD :(I->bool)->num) (B :I->bool)))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((f :(A->bool)->real)
                    ((INTERS :((A->bool)->bool)->A->bool)
                     (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                       (x :I->A->bool)) (B :I->bool))))))))))))))))
       (((!) :(num->bool)->bool)
        (\(n :num).
         ((((==>) :bool->bool->bool)
           ((((==>) :bool->bool->bool)
             (((!) :(num->bool)->bool)
              (\(m :num).
               ((((==>) :bool->bool->bool)
                 ((((<) :num->num->bool) (m :num)) (n :num)))
                (((!) :((I->bool)->bool)->bool)
                 (\(A :I->bool).
                  ((((==>) :bool->bool->bool)
                    ((((HAS_SIZE) :(I->bool)->num->bool) (A :I->bool))
                     (m :num)))
                   (((!) :((I->A->bool)->bool)->bool)
                    (\(x :I->A->bool).
                     ((((==>) :bool->bool->bool)
                       (((!) :(I->bool)->bool)
                        (\(a :I).
                         ((((==>) :bool->bool->bool)
                           ((((IN) :I->(I->bool)->bool) (a :I))
                            (A :I->bool)))
                          ((P :(A->bool)->bool)
                           ((x :I->A->bool) (a :I)))))))
                      ((((=) :real->real->bool)
                        ((f :(A->bool)->real)
                         ((UNIONS :((A->bool)->bool)->A->bool)
                          (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                            (x :I->A->bool)) (A :I->bool)))))
                       (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                         ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                          (\(v :I->bool).
                           (((?) :((I->bool)->bool)->bool)
                            (\(B :I->bool).
                             ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                                (v :I->bool))
                               ((((/\) :bool->bool->bool)
                                 ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (A :I->bool)))
                                (((~) :bool->bool)
                                 ((((=) :(I->bool)->(I->bool)->bool)
                                   (B :I->bool)) (EMPTY :I->bool)))))
                              (B :I->bool)))))))
                        (\(B :I->bool).
                         (((real_mul :real->real->real)
                           (((real_pow :real->num->real)
                             ((real_neg :real->real)
                              ((real_of_num :num->real)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            ((((+) :num->num->num)
                              ((CARD :(I->bool)->num) (B :I->bool)))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          ((f :(A->bool)->real)
                           ((INTERS :((A->bool)->bool)->A->bool)
                            (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                              (x :I->A->bool)) (B :I->bool))))))))))))))))))
            (((!) :((I->bool)->bool)->bool)
             (\(A :I->bool).
              ((((==>) :bool->bool->bool)
                ((((HAS_SIZE) :(I->bool)->num->bool) (A :I->bool))
                 (n :num)))
               (((!) :((I->A->bool)->bool)->bool)
                (\(x :I->A->bool).
                 ((((==>) :bool->bool->bool)
                   (((!) :(I->bool)->bool)
                    (\(a :I).
                     ((((==>) :bool->bool->bool)
                       ((((IN) :I->(I->bool)->bool) (a :I))
                        (A :I->bool)))
                      ((P :(A->bool)->bool) ((x :I->A->bool) (a :I)))))))
                  ((((=) :real->real->bool)
                    ((f :(A->bool)->real)
                     ((UNIONS :((A->bool)->bool)->A->bool)
                      (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                        (x :I->A->bool)) (A :I->bool)))))
                   (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                     ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                      (\(v :I->bool).
                       (((?) :((I->bool)->bool)->bool)
                        (\(B :I->bool).
                         ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                            (v :I->bool))
                           ((((/\) :bool->bool->bool)
                             ((((SUBSET) :(I->bool)->(I->bool)->bool)
                               (B :I->bool)) (A :I->bool)))
                            (((~) :bool->bool)
                             ((((=) :(I->bool)->(I->bool)->bool)
                               (B :I->bool)) (EMPTY :I->bool)))))
                          (B :I->bool)))))))
                    (\(B :I->bool).
                     (((real_mul :real->real->real)
                       (((real_pow :real->num->real)
                         ((real_neg :real->real)
                          ((real_of_num :num->real)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((((+) :num->num->num)
                          ((CARD :(I->bool)->num) (B :I->bool)))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))))
                      ((f :(A->bool)->real)
                       ((INTERS :((A->bool)->bool)->A->bool)
                        (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                          (x :I->A->bool)) (B :I->bool))))))))))))))))
          ((((==>) :bool->bool->bool)
            (((!) :(num->bool)->bool)
             (\(m :num).
              ((((==>) :bool->bool->bool)
                ((((<) :num->num->bool) (m :num))
                 ((SUC :num->num) (n :num))))
               (((!) :((I->bool)->bool)->bool)
                (\(A :I->bool).
                 ((((==>) :bool->bool->bool)
                   ((((HAS_SIZE) :(I->bool)->num->bool) (A :I->bool))
                    (m :num)))
                  (((!) :((I->A->bool)->bool)->bool)
                   (\(x :I->A->bool).
                    ((((==>) :bool->bool->bool)
                      (((!) :(I->bool)->bool)
                       (\(a :I).
                        ((((==>) :bool->bool->bool)
                          ((((IN) :I->(I->bool)->bool) (a :I))
                           (A :I->bool)))
                         ((P :(A->bool)->bool)
                          ((x :I->A->bool) (a :I)))))))
                     ((((=) :real->real->bool)
                       ((f :(A->bool)->real)
                        ((UNIONS :((A->bool)->bool)->A->bool)
                         (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                           (x :I->A->bool)) (A :I->bool)))))
                      (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                        ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                         (\(v :I->bool).
                          (((?) :((I->bool)->bool)->bool)
                           (\(B :I->bool).
                            ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                               (v :I->bool))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (A :I->bool)))
                               (((~) :bool->bool)
                                ((((=) :(I->bool)->(I->bool)->bool)
                                  (B :I->bool)) (EMPTY :I->bool)))))
                             (B :I->bool)))))))
                       (\(B :I->bool).
                        (((real_mul :real->real->real)
                          (((real_pow :real->num->real)
                            ((real_neg :real->real)
                             ((real_of_num :num->real)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           ((((+) :num->num->num)
                             ((CARD :(I->bool)->num) (B :I->bool)))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((f :(A->bool)->real)
                          ((INTERS :((A->bool)->bool)->A->bool)
                           (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x :I->A->bool)) (B :I->bool))))))))))))))))))
           (((!) :((I->bool)->bool)->bool)
            (\(A :I->bool).
             ((((==>) :bool->bool->bool)
               ((((HAS_SIZE) :(I->bool)->num->bool) (A :I->bool))
                ((SUC :num->num) (n :num))))
              (((!) :((I->A->bool)->bool)->bool)
               (\(x :I->A->bool).
                ((((==>) :bool->bool->bool)
                  (((!) :(I->bool)->bool)
                   (\(a :I).
                    ((((==>) :bool->bool->bool)
                      ((((IN) :I->(I->bool)->bool) (a :I))
                       (A :I->bool)))
                     ((P :(A->bool)->bool) ((x :I->A->bool) (a :I)))))))
                 ((((=) :real->real->bool)
                   ((f :(A->bool)->real)
                    ((UNIONS :((A->bool)->bool)->A->bool)
                     (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                       (x :I->A->bool)) (A :I->bool)))))
                  (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                    ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                     (\(v :I->bool).
                      (((?) :((I->bool)->bool)->bool)
                       (\(B :I->bool).
                        ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                           (v :I->bool))
                          ((((/\) :bool->bool->bool)
                            ((((SUBSET) :(I->bool)->(I->bool)->bool)
                              (B :I->bool)) (A :I->bool)))
                           (((~) :bool->bool)
                            ((((=) :(I->bool)->(I->bool)->bool)
                              (B :I->bool)) (EMPTY :I->bool)))))
                         (B :I->bool)))))))
                   (\(B :I->bool).
                    (((real_mul :real->real->real)
                      (((real_pow :real->num->real)
                        ((real_neg :real->real)
                         ((real_of_num :num->real)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))))
                       ((((+) :num->num->num)
                         ((CARD :(I->bool)->num) (B :I->bool)))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))))
                     ((f :(A->bool)->real)
                      ((INTERS :((A->bool)->bool)->A->bool)
                       (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                         (x :I->A->bool)) (B :I->bool))))))))))))))))))) [115]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [HAS_SIZE_CLAUSES; LEFT_IMP_EXISTS_THM]),6,5,4,114;
      (((!) :(num->bool)->bool)
       (\(n :num).
        ((((==>) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(m :num).
            ((((==>) :bool->bool->bool)
              ((((<) :num->num->bool) (m :num)) (n :num)))
             (((!) :((I->bool)->bool)->bool)
              (\(A :I->bool).
               ((((==>) :bool->bool->bool)
                 ((((HAS_SIZE) :(I->bool)->num->bool) (A :I->bool))
                  (m :num)))
                (((!) :((I->A->bool)->bool)->bool)
                 (\(x :I->A->bool).
                  ((((==>) :bool->bool->bool)
                    (((!) :(I->bool)->bool)
                     (\(a :I).
                      ((((==>) :bool->bool->bool)
                        ((((IN) :I->(I->bool)->bool) (a :I))
                         (A :I->bool)))
                       ((P :(A->bool)->bool) ((x :I->A->bool) (a :I)))))))
                   ((((=) :real->real->bool)
                     ((f :(A->bool)->real)
                      ((UNIONS :((A->bool)->bool)->A->bool)
                       (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                         (x :I->A->bool)) (A :I->bool)))))
                    (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                      ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                       (\(v :I->bool).
                        (((?) :((I->bool)->bool)->bool)
                         (\(B :I->bool).
                          ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                             (v :I->bool))
                            ((((/\) :bool->bool->bool)
                              ((((SUBSET) :(I->bool)->(I->bool)->bool)
                                (B :I->bool)) (A :I->bool)))
                             (((~) :bool->bool)
                              ((((=) :(I->bool)->(I->bool)->bool)
                                (B :I->bool)) (EMPTY :I->bool)))))
                           (B :I->bool)))))))
                     (\(B :I->bool).
                      (((real_mul :real->real->real)
                        (((real_pow :real->num->real)
                          ((real_neg :real->real)
                           ((real_of_num :num->real)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))
                         ((((+) :num->num->num)
                           ((CARD :(I->bool)->num) (B :I->bool)))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))))
                       ((f :(A->bool)->real)
                        ((INTERS :((A->bool)->bool)->A->bool)
                         (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                           (x :I->A->bool)) (B :I->bool))))))))))))))))))
         (((!) :((I->bool)->bool)->bool)
          (\(A :I->bool).
           ((((==>) :bool->bool->bool)
             ((((HAS_SIZE) :(I->bool)->num->bool) (A :I->bool))
              (n :num)))
            (((!) :((I->A->bool)->bool)->bool)
             (\(x :I->A->bool).
              ((((==>) :bool->bool->bool)
                (((!) :(I->bool)->bool)
                 (\(a :I).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :I->(I->bool)->bool) (a :I)) (A :I->bool)))
                   ((P :(A->bool)->bool) ((x :I->A->bool) (a :I)))))))
               ((((=) :real->real->bool)
                 ((f :(A->bool)->real)
                  ((UNIONS :((A->bool)->bool)->A->bool)
                   (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                     (x :I->A->bool)) (A :I->bool)))))
                (((sum :((I->bool)->bool)->((I->bool)->real)->real)
                  ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
                   (\(v :I->bool).
                    (((?) :((I->bool)->bool)->bool)
                     (\(B :I->bool).
                      ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                         (v :I->bool))
                        ((((/\) :bool->bool->bool)
                          ((((SUBSET) :(I->bool)->(I->bool)->bool)
                            (B :I->bool)) (A :I->bool)))
                         (((~) :bool->bool)
                          ((((=) :(I->bool)->(I->bool)->bool)
                            (B :I->bool)) (EMPTY :I->bool)))))
                       (B :I->bool)))))))
                 (\(B :I->bool).
                  (((real_mul :real->real->real)
                    (((real_pow :real->num->real)
                      ((real_neg :real->real)
                       ((real_of_num :num->real)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))))
                     ((((+) :num->num->num)
                       ((CARD :(I->bool)->num) (B :I->bool)))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((f :(A->bool)->real)
                    ((INTERS :((A->bool)->bool)->A->bool)
                     (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                       (x :I->A->bool)) (B :I->bool))))))))))))))))) [116]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC num_INDUCTION),6,5,4,115;
      !(n:num) (A:I->bool).
          (A:I->bool) HAS_SIZE (n:num)
          ==> (!(x:I->A->bool).
                   (!(a:I).
                        (a:I) IN (A:I->bool)
                        ==> (P:(A->bool)->bool) ((x:I->A->bool) (a:I)))
                   ==> (f:(A->bool)->real)
                       ((UNIONS:((A->bool)->bool)->A->bool)
                       ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                        (x:I->A->bool)
                       (A:I->bool))) =
                       (sum:((I->bool)->bool)->((I->bool)->real)->real)
                       {(B:I->bool) | (B:I->bool) SUBSET (A:I->bool) /\
                                      ~((B:I->bool) = {})}
                       (\(B:I->bool).
                            (real_mul:real->real->real)
                            ((real_pow:real->num->real)
                             ((real_neg:real->real)
                             ((real_of_num:num->real)1))
                            ((CARD:(I->bool)->num) (B:I->bool) + 1))
                            ((f:(A->bool)->real)
                            ((INTERS:((A->bool)->bool)->A->bool)
                            ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                             (x:I->A->bool)
                            (B:I->bool)))))) [117]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC num_WF),6,5,4,116;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (MESON [HAS_SIZE]
     (parse_term "(!n s. s HAS_SIZE n ==> P s) ==> (!s. FINITE s ==> P s)"))),6,5,4,117;
    (!(s:A->bool) (t:A->bool).
         (P:(A->bool)->bool) (s:A->bool) /\
         (P:(A->bool)->bool) (t:A->bool) /\
         (DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool) (t:A->bool)
         ==> (f:(A->bool)->real) ((s:A->bool) UNION (t:A->bool)) =
             (real_add:real->real->real)
             ((f:(A->bool)->real) (s:A->bool))
             ((f:(A->bool)->real) (t:A->bool))) /\
    (P:(A->bool)->bool) {} /\
    (!(s:A->bool) (t:A->bool).
         (P:(A->bool)->bool) (s:A->bool) /\
         (P:(A->bool)->bool) (t:A->bool)
         ==> (P:(A->bool)->bool) ((s:A->bool) INTER (t:A->bool)) /\
             (P:(A->bool)->bool) ((s:A->bool) UNION (t:A->bool)) /\
             (P:(A->bool)->bool) ((s:A->bool) DIFF (t:A->bool)))
    ==> (!(A:I->bool).
             (FINITE:(I->bool)->bool) (A:I->bool)
             ==> (!(x:I->A->bool).
                      (!(a:I).
                           (a:I) IN (A:I->bool)
                           ==> (P:(A->bool)->bool)
                               ((x:I->A->bool) (a:I)))
                      ==> (f:(A->bool)->real)
                          ((UNIONS:((A->bool)->bool)->A->bool)
                          ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                           (x:I->A->bool)
                          (A:I->bool))) =
                          (sum:((I->bool)->bool)->((I->bool)->real)->real)
                          {(B:I->bool) | 
                          (B:I->bool) SUBSET (A:I->bool) /\
                          ~((B:I->bool) = {})}
                          (\(B:I->bool).
                               (real_mul:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_neg:real->real)
                                ((real_of_num:num->real)1))
                               ((CARD:(I->bool)->num) (B:I->bool) + 1))
                               ((f:(A->bool)->real)
                               ((INTERS:((A->bool)->bool)->A->bool)
                               ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                                (x:I->A->bool)
                               (B:I->bool))))))) [118]
      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
    (!(s:A->bool) (t:A->bool).
         (P:(A->bool)->bool) (s:A->bool)
         ==> (P:(A->bool)->bool) (t:A->bool) /\
             (DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool)
             (t:A->bool)
         ==> (f:(A->bool)->real) ((s:A->bool) UNION (t:A->bool)) =
             (real_add:real->real->real)
             ((f:(A->bool)->real) (s:A->bool))
             ((f:(A->bool)->real) (t:A->bool))) /\
    (P:(A->bool)->bool) {} /\
    (!(s:A->bool) (t:A->bool).
         (P:(A->bool)->bool) (s:A->bool)
         ==> (P:(A->bool)->bool) (t:A->bool)
         ==> (P:(A->bool)->bool) ((s:A->bool) INTER (t:A->bool)) /\
             (P:(A->bool)->bool) ((s:A->bool) UNION (t:A->bool)) /\
             (P:(A->bool)->bool) ((s:A->bool) DIFF (t:A->bool)))
    ==> (!(A:I->bool).
             (FINITE:(I->bool)->bool) (A:I->bool)
             ==> (!(x:I->A->bool).
                      (!(a:I).
                           (a:I) IN (A:I->bool)
                           ==> (P:(A->bool)->bool)
                               ((x:I->A->bool) (a:I)))
                      ==> (f:(A->bool)->real)
                          ((UNIONS:((A->bool)->bool)->A->bool)
                          ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                           (x:I->A->bool)
                          (A:I->bool))) =
                          (sum:((I->bool)->bool)->((I->bool)->real)->real)
                          {(B:I->bool) | 
                          (B:I->bool) SUBSET (A:I->bool) /\
                          ~((B:I->bool) = {})}
                          (\(B:I->bool).
                               (real_mul:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_neg:real->real)
                                ((real_of_num:num->real)1))
                               ((CARD:(I->bool)->num) (B:I->bool) + 1))
                               ((f:(A->bool)->real)
                               ((INTERS:((A->bool)->bool)->A->bool)
                               ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                                (x:I->A->bool)
                               (B:I->bool))))))) [119]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_IMP]),118;
    (!(s:A->bool).
         (P:(A->bool)->bool) (s:A->bool)
         ==> (!(t:A->bool).
                  (P:(A->bool)->bool) (t:A->bool) /\
                  (DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool)
                  (t:A->bool)
                  ==> (f:(A->bool)->real)
                      ((s:A->bool) UNION (t:A->bool)) =
                      (real_add:real->real->real)
                      ((f:(A->bool)->real) (s:A->bool))
                      ((f:(A->bool)->real) (t:A->bool)))) /\
    (P:(A->bool)->bool) {} /\
    (!(s:A->bool).
         (P:(A->bool)->bool) (s:A->bool)
         ==> (!(t:A->bool).
                  (P:(A->bool)->bool) (t:A->bool)
                  ==> (P:(A->bool)->bool)
                      ((s:A->bool) INTER (t:A->bool)) /\
                      (P:(A->bool)->bool)
                      ((s:A->bool) UNION (t:A->bool)) /\
                      (P:(A->bool)->bool)
                      ((s:A->bool) DIFF (t:A->bool))))
    ==> (!(A:I->bool).
             (FINITE:(I->bool)->bool) (A:I->bool)
             ==> (!(x:I->A->bool).
                      (!(a:I).
                           (a:I) IN (A:I->bool)
                           ==> (P:(A->bool)->bool)
                               ((x:I->A->bool) (a:I)))
                      ==> (f:(A->bool)->real)
                          ((UNIONS:((A->bool)->bool)->A->bool)
                          ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                           (x:I->A->bool)
                          (A:I->bool))) =
                          (sum:((I->bool)->bool)->((I->bool)->real)->real)
                          {(B:I->bool) | 
                          (B:I->bool) SUBSET (A:I->bool) /\
                          ~((B:I->bool) = {})}
                          (\(B:I->bool).
                               (real_mul:real->real->real)
                               ((real_pow:real->num->real)
                                ((real_neg:real->real)
                                ((real_of_num:num->real)1))
                               ((CARD:(I->bool)->num) (B:I->bool) + 1))
                               ((f:(A->bool)->real)
                               ((INTERS:((A->bool)->bool)->A->bool)
                               ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
                                (x:I->A->bool)
                               (B:I->bool))))))) [120]
      by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC ((o) LAND_CONV ONCE_DEPTH_CONV) [RIGHT_IMP_FORALL_THM]),119;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_IMP; GSYM CONJ_ASSOC]),120;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),2;
|miz}));;

let INCLUSION_EXCLUSION_REAL_RESTRICTED = Miz3_inline.prove
 (`!P (f:(A->bool)->real) (A:(A->bool)->bool).
        (!s t. P s /\ P t /\ DISJOINT s t
               ==> f(s UNION t) = f(s) + f(t)) /\
        P {} /\
        (!s t. P s /\ P t ==> P(s INTER t) /\ P(s UNION t) /\ P(s DIFF t)) /\
        FINITE A /\ (!a. a IN A ==> P(a))
        ==> f(UNIONS A) =
            sum {B | B SUBSET A /\ ~(B = {})}
                (\B. (-- &1) pow (CARD B + 1) * f(INTERS B))`,
  ("@binding:100/inclusion_exclusion.ml:139:4:INCLUSION_EXCLUSION_REAL_RESTRICTED:0", {miz|!(P:(A->bool)->bool) (f:(A->bool)->real) (A:(A->bool)->bool).
    (!(s:A->bool) (t:A->bool).
         (P:(A->bool)->bool) (s:A->bool) /\
         (P:(A->bool)->bool) (t:A->bool) /\
         (DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool) (t:A->bool)
         ==> (f:(A->bool)->real) ((s:A->bool) UNION (t:A->bool)) =
             (real_add:real->real->real)
             ((f:(A->bool)->real) (s:A->bool))
             ((f:(A->bool)->real) (t:A->bool))) /\
    (P:(A->bool)->bool) {} /\
    (!(s:A->bool) (t:A->bool).
         (P:(A->bool)->bool) (s:A->bool) /\
         (P:(A->bool)->bool) (t:A->bool)
         ==> (P:(A->bool)->bool) ((s:A->bool) INTER (t:A->bool)) /\
             (P:(A->bool)->bool) ((s:A->bool) UNION (t:A->bool)) /\
             (P:(A->bool)->bool) ((s:A->bool) DIFF (t:A->bool))) /\
    (FINITE:((A->bool)->bool)->bool) (A:(A->bool)->bool) /\
    (!(a:A->bool).
         (a:A->bool) IN (A:(A->bool)->bool)
         ==> (P:(A->bool)->bool) (a:A->bool))
    ==> (f:(A->bool)->real)
        ((UNIONS:((A->bool)->bool)->A->bool) (A:(A->bool)->bool)) =
        (sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
        {(B:(A->bool)->bool) | (B:(A->bool)->bool) SUBSET
                               (A:(A->bool)->bool) /\
                               ~((B:(A->bool)->bool) = {})}
        (\(B:(A->bool)->bool).
             (real_mul:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             ((CARD:((A->bool)->bool)->num) (B:(A->bool)->bool) + 1))
             ((f:(A->bool)->real)
             ((INTERS:((A->bool)->bool)->A->bool) (B:(A->bool)->bool)))) [1]
proof
  !(P:(A->bool)->bool) (A:(A->bool)->bool) (f:(A->bool)->real).
      (!(a:A->bool).
           (a:A->bool) IN (A:(A->bool)->bool)
           ==> (P:(A->bool)->bool) (a:A->bool))
      ==> (FINITE:((A->bool)->bool)->bool) (A:(A->bool)->bool)
      ==> (!(s:A->bool) (t:A->bool).
               (P:(A->bool)->bool) (s:A->bool) /\
               (P:(A->bool)->bool) (t:A->bool)
               ==> (P:(A->bool)->bool) ((s:A->bool) INTER (t:A->bool)) /\
                   (P:(A->bool)->bool) ((s:A->bool) UNION (t:A->bool)) /\
                   (P:(A->bool)->bool) ((s:A->bool) DIFF (t:A->bool)))
      ==> (P:(A->bool)->bool) {}
      ==> (!(s:A->bool) (t:A->bool).
               (P:(A->bool)->bool) (s:A->bool) /\
               (P:(A->bool)->bool) (t:A->bool) /\
               (DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool)
               (t:A->bool)
               ==> (f:(A->bool)->real) ((s:A->bool) UNION (t:A->bool)) =
                   (real_add:real->real->real)
                   ((f:(A->bool)->real) (s:A->bool))
                   ((f:(A->bool)->real) (t:A->bool)))
      ==> (f:(A->bool)->real)
          ((UNIONS:((A->bool)->bool)->A->bool) (A:(A->bool)->bool)) =
          (sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
          {(B:(A->bool)->bool) | (B:(A->bool)->bool) SUBSET
                                 (A:(A->bool)->bool) /\
                                 ~((B:(A->bool)->bool) = {})}
          (\(B:(A->bool)->bool).
               (real_mul:real->real->real)
               ((real_pow:real->num->real)
                ((real_neg:real->real) ((real_of_num:num->real)1))
               ((CARD:((A->bool)->bool)->num) (B:(A->bool)->bool) + 1))
               ((f:(A->bool)->real)
               ((INTERS:((A->bool)->bool)->A->bool)
               (B:(A->bool)->bool)))) [2]
  proof
    let P A be (A->bool)->bool;
    let f be (A->bool)->real;
    assume !(a:A->bool).
               (a:A->bool) IN (A:(A->bool)->bool)
               ==> (P:(A->bool)->bool) (a:A->bool) [3];
    assume (FINITE:((A->bool)->bool)->bool) (A:(A->bool)->bool) [4];
    assume !(s:A->bool) (t:A->bool).
               (P:(A->bool)->bool) (s:A->bool) /\
               (P:(A->bool)->bool) (t:A->bool)
               ==> (P:(A->bool)->bool) ((s:A->bool) INTER (t:A->bool)) /\
                   (P:(A->bool)->bool) ((s:A->bool) UNION (t:A->bool)) /\
                   (P:(A->bool)->bool) ((s:A->bool) DIFF (t:A->bool)) [5];
    assume (P:(A->bool)->bool) {} [6];
    assume !(s:A->bool) (t:A->bool).
               (P:(A->bool)->bool) (s:A->bool) /\
               (P:(A->bool)->bool) (t:A->bool) /\
               (DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool)
               (t:A->bool)
               ==> (f:(A->bool)->real) ((s:A->bool) UNION (t:A->bool)) =
                   (real_add:real->real->real)
                   ((f:(A->bool)->real) (s:A->bool))
                   ((f:(A->bool)->real) (t:A->bool)) [7];
    ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((!) :((A->bool)->bool)->bool)
         (\(s :A->bool).
          (((!) :((A->bool)->bool)->bool)
           (\(t :A->bool).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((P :(A->bool)->bool) (s :A->bool)))
               ((((/\) :bool->bool->bool)
                 ((P :(A->bool)->bool) (t :A->bool)))
                (((DISJOINT :(A->bool)->(A->bool)->bool) (s :A->bool))
                 (t :A->bool)))))
             ((((=) :real->real->bool)
               ((f :(A->bool)->real)
                ((((UNION) :(A->bool)->(A->bool)->A->bool)
                  (s :A->bool)) (t :A->bool))))
              (((real_add :real->real->real)
                ((f :(A->bool)->real) (s :A->bool)))
               ((f :(A->bool)->real) (t :A->bool))))))))))
       ((((/\) :bool->bool->bool)
         ((P :(A->bool)->bool) (EMPTY :A->bool)))
        ((((/\) :bool->bool->bool)
          (((!) :((A->bool)->bool)->bool)
           (\(s :A->bool).
            (((!) :((A->bool)->bool)->bool)
             (\(t :A->bool).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((P :(A->bool)->bool) (s :A->bool)))
                 ((P :(A->bool)->bool) (t :A->bool))))
               ((((/\) :bool->bool->bool)
                 ((P :(A->bool)->bool)
                  ((((INTER) :(A->bool)->(A->bool)->A->bool)
                    (s :A->bool)) (t :A->bool))))
                ((((/\) :bool->bool->bool)
                  ((P :(A->bool)->bool)
                   ((((UNION) :(A->bool)->(A->bool)->A->bool)
                     (s :A->bool)) (t :A->bool))))
                 ((P :(A->bool)->bool)
                  ((((DIFF) :(A->bool)->(A->bool)->A->bool)
                    (s :A->bool)) (t :A->bool)))))))))))
         ((((/\) :bool->bool->bool)
           ((FINITE :((A->bool)->bool)->bool) (A :(A->bool)->bool)))
          (((!) :((A->bool)->bool)->bool)
           (\(a :A->bool).
            ((((==>) :bool->bool->bool)
              ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                (a :A->bool)) (A :(A->bool)->bool)))
             ((P :(A->bool)->bool)
              ((\(x :A->bool). (x :A->bool)) (a :A->bool)))))))))))
     ((((=) :real->real->bool)
       ((f :(A->bool)->real)
        ((UNIONS :((A->bool)->bool)->A->bool)
         (((IMAGE :((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
           (\(x :A->bool). (x :A->bool))) (A :(A->bool)->bool)))))
      (((sum :(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
        ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
         (\(v :(A->bool)->bool).
          (((?) :(((A->bool)->bool)->bool)->bool)
           (\(B :(A->bool)->bool).
            ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
               (v :(A->bool)->bool))
              ((((/\) :bool->bool->bool)
                ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
                  (B :(A->bool)->bool)) (A :(A->bool)->bool)))
               (((~) :bool->bool)
                ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
                  (B :(A->bool)->bool)) (EMPTY :(A->bool)->bool)))))
             (B :(A->bool)->bool)))))))
       (\(B :(A->bool)->bool).
        (((real_mul :real->real->real)
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((+) :num->num->num)
             ((CARD :((A->bool)->bool)->num) (B :(A->bool)->bool)))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((f :(A->bool)->real)
          ((INTERS :((A->bool)->bool)->A->bool)
           (((IMAGE :((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
             (\(x :A->bool). (x :A->bool))) (B :(A->bool)->bool))))))))))
    ((((=) :real->real->bool)
     ((f :(A->bool)->real)
      ((UNIONS :((A->bool)->bool)->A->bool) (A :(A->bool)->bool))))
    (((sum :(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
      ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
       (\(v :(A->bool)->bool).
        (((?) :(((A->bool)->bool)->bool)->bool)
         (\(B :(A->bool)->bool).
          ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
             (v :(A->bool)->bool))
            ((((/\) :bool->bool->bool)
              ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
                (B :(A->bool)->bool)) (A :(A->bool)->bool)))
             (((~) :bool->bool)
              ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
                (B :(A->bool)->bool)) (EMPTY :(A->bool)->bool)))))
           (B :(A->bool)->bool)))))))
     (\(B :(A->bool)->bool).
      (((real_mul :real->real->real)
        (((real_pow :real->num->real)
          ((real_neg :real->real)
           ((real_of_num :num->real)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((((+) :num->num->num)
           ((CARD :((A->bool)->bool)->num) (B :(A->bool)->bool)))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((f :(A->bool)->real)
        ((INTERS :((A->bool)->bool)->A->bool) (B :(A->bool)->bool)))))))) [8]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [IMAGE_ID])),7,6,5,4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "P:(A->bool)->bool";
     parse_term "f:(A->bool)->real";
     parse_term "A:(A->bool)->bool";
     parse_term "\\x:A->bool. x"] INCLUSION_EXCLUSION_REAL_RESTRICTED_INDEXED)),7,6,5,4,3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Versions for unrestrictedly additive functions.                           *)
(* ------------------------------------------------------------------------- *)

let INCLUSION_EXCLUSION_REAL_INDEXED = Miz3_inline.prove
 (`!(f:(A->bool)->real) (A:I->bool) (x:I->(A->bool)).
        (!s t. DISJOINT s t ==> f(s UNION t) = f(s) + f(t)) /\ FINITE A
        ==> f(UNIONS(IMAGE x A)) =
            sum {B | B SUBSET A /\ ~(B = {})}
                (\B. (-- &1) pow (CARD B + 1) * f(INTERS(IMAGE x B)))`,
  ("@binding:100/inclusion_exclusion.ml:159:4:INCLUSION_EXCLUSION_REAL_INDEXED:0", {miz|!(f:(A->bool)->real) (A:I->bool) (x:I->A->bool).
    (!(s:A->bool) (t:A->bool).
         (DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool) (t:A->bool)
         ==> (f:(A->bool)->real) ((s:A->bool) UNION (t:A->bool)) =
             (real_add:real->real->real)
             ((f:(A->bool)->real) (s:A->bool))
             ((f:(A->bool)->real) (t:A->bool))) /\
    (FINITE:(I->bool)->bool) (A:I->bool)
    ==> (f:(A->bool)->real)
        ((UNIONS:((A->bool)->bool)->A->bool)
        ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
         (x:I->A->bool)
        (A:I->bool))) =
        (sum:((I->bool)->bool)->((I->bool)->real)->real)
        {(B:I->bool) | (B:I->bool) SUBSET (A:I->bool) /\
                       ~((B:I->bool) = {})}
        (\(B:I->bool).
             (real_mul:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             ((CARD:(I->bool)->num) (B:I->bool) + 1))
             ((f:(A->bool)->real)
             ((INTERS:((A->bool)->bool)->A->bool)
             ((IMAGE:(I->A->bool)->(I->bool)->(A->bool)->bool)
              (x:I->A->bool)
             (B:I->bool))))) [1]
proof
  ((((==>) :bool->bool->bool)
    (((!) :(((A->bool)->real)->bool)->bool)
     (\(f :(A->bool)->real).
      (((!) :((I->bool)->bool)->bool)
       (\(A :I->bool).
        (((!) :((I->A->bool)->bool)->bool)
         (\(x :I->A->bool).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((!) :((A->bool)->bool)->bool)
               (\(s :A->bool).
                (((!) :((A->bool)->bool)->bool)
                 (\(t :A->bool).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((\(x :A->bool). (T :bool)) (s :A->bool)))
                     ((((/\) :bool->bool->bool)
                       ((\(x :A->bool). (T :bool)) (t :A->bool)))
                      (((DISJOINT :(A->bool)->(A->bool)->bool)
                        (s :A->bool)) (t :A->bool)))))
                   ((((=) :real->real->bool)
                     ((f :(A->bool)->real)
                      ((((UNION) :(A->bool)->(A->bool)->A->bool)
                        (s :A->bool)) (t :A->bool))))
                    (((real_add :real->real->real)
                      ((f :(A->bool)->real) (s :A->bool)))
                     ((f :(A->bool)->real) (t :A->bool))))))))))
             ((((/\) :bool->bool->bool)
               ((\(x :A->bool). (T :bool)) (EMPTY :A->bool)))
              ((((/\) :bool->bool->bool)
                (((!) :((A->bool)->bool)->bool)
                 (\(s :A->bool).
                  (((!) :((A->bool)->bool)->bool)
                   (\(t :A->bool).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((\(x :A->bool). (T :bool)) (s :A->bool)))
                       ((\(x :A->bool). (T :bool)) (t :A->bool))))
                     ((((/\) :bool->bool->bool)
                       ((\(x :A->bool). (T :bool))
                        ((((INTER) :(A->bool)->(A->bool)->A->bool)
                          (s :A->bool)) (t :A->bool))))
                      ((((/\) :bool->bool->bool)
                        ((\(x :A->bool). (T :bool))
                         ((((UNION) :(A->bool)->(A->bool)->A->bool)
                           (s :A->bool)) (t :A->bool))))
                       ((\(x :A->bool). (T :bool))
                        ((((DIFF) :(A->bool)->(A->bool)->A->bool)
                          (s :A->bool)) (t :A->bool)))))))))))
               ((((/\) :bool->bool->bool)
                 ((FINITE :(I->bool)->bool) (A :I->bool)))
                (((!) :(I->bool)->bool)
                 (\(a :I).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :I->(I->bool)->bool) (a :I)) (A :I->bool)))
                   ((\(x :A->bool). (T :bool))
                    ((x :I->A->bool) (a :I)))))))))))
           ((((=) :real->real->bool)
             ((f :(A->bool)->real)
              ((UNIONS :((A->bool)->bool)->A->bool)
               (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                 (x :I->A->bool)) (A :I->bool)))))
            (((sum :((I->bool)->bool)->((I->bool)->real)->real)
              ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
               (\(v :I->bool).
                (((?) :((I->bool)->bool)->bool)
                 (\(B :I->bool).
                  ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                     (v :I->bool))
                    ((((/\) :bool->bool->bool)
                      ((((SUBSET) :(I->bool)->(I->bool)->bool)
                        (B :I->bool)) (A :I->bool)))
                     (((~) :bool->bool)
                      ((((=) :(I->bool)->(I->bool)->bool) (B :I->bool))
                       (EMPTY :I->bool))))) (B :I->bool)))))))
             (\(B :I->bool).
              (((real_mul :real->real->real)
                (((real_pow :real->num->real)
                  ((real_neg :real->real)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((+) :num->num->num)
                   ((CARD :(I->bool)->num) (B :I->bool)))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((f :(A->bool)->real)
                ((INTERS :((A->bool)->bool)->A->bool)
                 (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                   (x :I->A->bool)) (B :I->bool))))))))))))))))
   (((!) :(((A->bool)->real)->bool)->bool)
    (\(f :(A->bool)->real).
     (((!) :((I->bool)->bool)->bool)
      (\(A :I->bool).
       (((!) :((I->A->bool)->bool)->bool)
        (\(x :I->A->bool).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             (((!) :((A->bool)->bool)->bool)
              (\(s :A->bool).
               (((!) :((A->bool)->bool)->bool)
                (\(t :A->bool).
                 ((((==>) :bool->bool->bool)
                   (((DISJOINT :(A->bool)->(A->bool)->bool)
                     (s :A->bool)) (t :A->bool)))
                  ((((=) :real->real->bool)
                    ((f :(A->bool)->real)
                     ((((UNION) :(A->bool)->(A->bool)->A->bool)
                       (s :A->bool)) (t :A->bool))))
                   (((real_add :real->real->real)
                     ((f :(A->bool)->real) (s :A->bool)))
                    ((f :(A->bool)->real) (t :A->bool))))))))))
            ((FINITE :(I->bool)->bool) (A :I->bool))))
          ((((=) :real->real->bool)
            ((f :(A->bool)->real)
             ((UNIONS :((A->bool)->bool)->A->bool)
              (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                (x :I->A->bool)) (A :I->bool)))))
           (((sum :((I->bool)->bool)->((I->bool)->real)->real)
             ((GSPEC :((I->bool)->bool)->(I->bool)->bool)
              (\(v :I->bool).
               (((?) :((I->bool)->bool)->bool)
                (\(B :I->bool).
                 ((((SETSPEC :(I->bool)->bool->(I->bool)->bool)
                    (v :I->bool))
                   ((((/\) :bool->bool->bool)
                     ((((SUBSET) :(I->bool)->(I->bool)->bool)
                       (B :I->bool)) (A :I->bool)))
                    (((~) :bool->bool)
                     ((((=) :(I->bool)->(I->bool)->bool) (B :I->bool))
                      (EMPTY :I->bool))))) (B :I->bool)))))))
            (\(B :I->bool).
             (((real_mul :real->real->real)
               (((real_pow :real->num->real)
                 ((real_neg :real->real)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((((+) :num->num->num)
                  ((CARD :(I->bool)->num) (B :I->bool)))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((f :(A->bool)->real)
               ((INTERS :((A->bool)->bool)->A->bool)
                (((IMAGE :(I->A->bool)->(I->bool)->(A->bool)->bool)
                  (x :I->A->bool)) (B :I->bool)))))))))))))))) [2]
    by MIZ3_HOL_RAW (fun () -> (fun _ -> (REWRITE_TAC [])));
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (ISPEC (parse_term "\\x:A->bool. T")
     INCLUSION_EXCLUSION_REAL_RESTRICTED_INDEXED)),2;
|miz}));;

let INCLUSION_EXCLUSION_REAL = Miz3_inline.prove
 (`!(f:(A->bool)->real) (A:(A->bool)->bool).
        (!s t. DISJOINT s t ==> f(s UNION t) = f(s) + f(t)) /\ FINITE A
        ==> f(UNIONS A) =
            sum {B | B SUBSET A /\ ~(B = {})}
                (\B. (-- &1) pow (CARD B + 1) * f(INTERS B))`,
  ("@binding:100/inclusion_exclusion.ml:169:4:INCLUSION_EXCLUSION_REAL:0", {miz|!(f:(A->bool)->real) (A:(A->bool)->bool).
    (!(s:A->bool) (t:A->bool).
         (DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool) (t:A->bool)
         ==> (f:(A->bool)->real) ((s:A->bool) UNION (t:A->bool)) =
             (real_add:real->real->real)
             ((f:(A->bool)->real) (s:A->bool))
             ((f:(A->bool)->real) (t:A->bool))) /\
    (FINITE:((A->bool)->bool)->bool) (A:(A->bool)->bool)
    ==> (f:(A->bool)->real)
        ((UNIONS:((A->bool)->bool)->A->bool) (A:(A->bool)->bool)) =
        (sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
        {(B:(A->bool)->bool) | (B:(A->bool)->bool) SUBSET
                               (A:(A->bool)->bool) /\
                               ~((B:(A->bool)->bool) = {})}
        (\(B:(A->bool)->bool).
             (real_mul:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             ((CARD:((A->bool)->bool)->num) (B:(A->bool)->bool) + 1))
             ((f:(A->bool)->real)
             ((INTERS:((A->bool)->bool)->A->bool) (B:(A->bool)->bool)))) [1]
proof
  !(A:(A->bool)->bool) (f:(A->bool)->real).
      (FINITE:((A->bool)->bool)->bool) (A:(A->bool)->bool)
      ==> (!(s:A->bool) (t:A->bool).
               (DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool)
               (t:A->bool)
               ==> (f:(A->bool)->real) ((s:A->bool) UNION (t:A->bool)) =
                   (real_add:real->real->real)
                   ((f:(A->bool)->real) (s:A->bool))
                   ((f:(A->bool)->real) (t:A->bool)))
      ==> (f:(A->bool)->real)
          ((UNIONS:((A->bool)->bool)->A->bool) (A:(A->bool)->bool)) =
          (sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
          {(B:(A->bool)->bool) | (B:(A->bool)->bool) SUBSET
                                 (A:(A->bool)->bool) /\
                                 ~((B:(A->bool)->bool) = {})}
          (\(B:(A->bool)->bool).
               (real_mul:real->real->real)
               ((real_pow:real->num->real)
                ((real_neg:real->real) ((real_of_num:num->real)1))
               ((CARD:((A->bool)->bool)->num) (B:(A->bool)->bool) + 1))
               ((f:(A->bool)->real)
               ((INTERS:((A->bool)->bool)->A->bool)
               (B:(A->bool)->bool)))) [2]
  proof
    let A be (A->bool)->bool;
    let f be (A->bool)->real;
    assume (FINITE:((A->bool)->bool)->bool) (A:(A->bool)->bool) [3];
    assume !(s:A->bool) (t:A->bool).
               (DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool)
               (t:A->bool)
               ==> (f:(A->bool)->real) ((s:A->bool) UNION (t:A->bool)) =
                   (real_add:real->real->real)
                   ((f:(A->bool)->real) (s:A->bool))
                   ((f:(A->bool)->real) (t:A->bool)) [4];
    ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        (((!) :((A->bool)->bool)->bool)
         (\(s :A->bool).
          (((!) :((A->bool)->bool)->bool)
           (\(t :A->bool).
            ((((==>) :bool->bool->bool)
              (((DISJOINT :(A->bool)->(A->bool)->bool) (s :A->bool))
               (t :A->bool)))
             ((((=) :real->real->bool)
               ((f :(A->bool)->real)
                ((((UNION) :(A->bool)->(A->bool)->A->bool)
                  (s :A->bool)) (t :A->bool))))
              (((real_add :real->real->real)
                ((f :(A->bool)->real) (s :A->bool)))
               ((f :(A->bool)->real) (t :A->bool))))))))))
       ((FINITE :((A->bool)->bool)->bool) (A :(A->bool)->bool))))
     ((((=) :real->real->bool)
       ((f :(A->bool)->real)
        ((UNIONS :((A->bool)->bool)->A->bool)
         (((IMAGE :((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
           (\(x :A->bool). (x :A->bool))) (A :(A->bool)->bool)))))
      (((sum :(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
        ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
         (\(v :(A->bool)->bool).
          (((?) :(((A->bool)->bool)->bool)->bool)
           (\(B :(A->bool)->bool).
            ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
               (v :(A->bool)->bool))
              ((((/\) :bool->bool->bool)
                ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
                  (B :(A->bool)->bool)) (A :(A->bool)->bool)))
               (((~) :bool->bool)
                ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
                  (B :(A->bool)->bool)) (EMPTY :(A->bool)->bool)))))
             (B :(A->bool)->bool)))))))
       (\(B :(A->bool)->bool).
        (((real_mul :real->real->real)
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((+) :num->num->num)
             ((CARD :((A->bool)->bool)->num) (B :(A->bool)->bool)))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((f :(A->bool)->real)
          ((INTERS :((A->bool)->bool)->A->bool)
           (((IMAGE :((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
             (\(x :A->bool). (x :A->bool))) (B :(A->bool)->bool))))))))))
    ((((=) :real->real->bool)
     ((f :(A->bool)->real)
      ((UNIONS :((A->bool)->bool)->A->bool) (A :(A->bool)->bool))))
    (((sum :(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
      ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
       (\(v :(A->bool)->bool).
        (((?) :(((A->bool)->bool)->bool)->bool)
         (\(B :(A->bool)->bool).
          ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
             (v :(A->bool)->bool))
            ((((/\) :bool->bool->bool)
              ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
                (B :(A->bool)->bool)) (A :(A->bool)->bool)))
             (((~) :bool->bool)
              ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
                (B :(A->bool)->bool)) (EMPTY :(A->bool)->bool)))))
           (B :(A->bool)->bool)))))))
     (\(B :(A->bool)->bool).
      (((real_mul :real->real->real)
        (((real_pow :real->num->real)
          ((real_neg :real->real)
           ((real_of_num :num->real)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((((+) :num->num->num)
           ((CARD :((A->bool)->bool)->num) (B :(A->bool)->bool)))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((f :(A->bool)->real)
        ((INTERS :((A->bool)->bool)->A->bool) (B :(A->bool)->bool)))))))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [IMAGE_ID]),4,3;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "f:(A->bool)->real";
     parse_term "A:(A->bool)->bool";
     parse_term "\\x:A->bool. x"] INCLUSION_EXCLUSION_REAL_INDEXED)),4,3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Special case of cardinality, the most common case.                        *)
(* ------------------------------------------------------------------------- *)

let INCLUSION_EXCLUSION = Miz3_inline.prove
 (`!s:(A->bool)->bool.
        FINITE s /\ (!k. k IN s ==> FINITE k)
        ==> &(CARD(UNIONS s)) =
                sum {t | t SUBSET s /\ ~(t = {})}
                    (\t. (-- &1) pow (CARD t + 1) * &(CARD(INTERS t)))`,
  ("@binding:100/inclusion_exclusion.ml:184:4:INCLUSION_EXCLUSION:0", {miz|!(s:(A->bool)->bool).
    (FINITE:((A->bool)->bool)->bool) (s:(A->bool)->bool) /\
    (!(k:A->bool).
         (k:A->bool) IN (s:(A->bool)->bool)
         ==> (FINITE:(A->bool)->bool) (k:A->bool))
    ==> (real_of_num:num->real)((CARD:(A->bool)->num)
                               ((UNIONS:((A->bool)->bool)->A->bool)
                               (s:(A->bool)->bool))) =
        (sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
        {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                               (s:(A->bool)->bool) /\
                               ~((t:(A->bool)->bool) = {})}
        (\(t:(A->bool)->bool).
             (real_mul:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             ((CARD:((A->bool)->bool)->num) (t:(A->bool)->bool) + 1))
             ((real_of_num:num->real)((CARD:(A->bool)->num)
                                     ((INTERS:((A->bool)->bool)->A->bool)
                                     (t:(A->bool)->bool))))) [1]
proof
  !(s:(A->bool)->bool).
      (!(k:A->bool).
           (k:A->bool) IN (s:(A->bool)->bool)
           ==> (FINITE:(A->bool)->bool) (k:A->bool))
      ==> (FINITE:((A->bool)->bool)->bool) (s:(A->bool)->bool)
      ==> (real_of_num:num->real)((CARD:(A->bool)->num)
                                 ((UNIONS:((A->bool)->bool)->A->bool)
                                 (s:(A->bool)->bool))) =
          (sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
          {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                                 (s:(A->bool)->bool) /\
                                 ~((t:(A->bool)->bool) = {})}
          (\(t:(A->bool)->bool).
               (real_mul:real->real->real)
               ((real_pow:real->num->real)
                ((real_neg:real->real) ((real_of_num:num->real)1))
               ((CARD:((A->bool)->bool)->num) (t:(A->bool)->bool) + 1))
               ((real_of_num:num->real)((CARD:(A->bool)->num)
                                       ((INTERS:((A->bool)->bool)->A->bool)
                                       (t:(A->bool)->bool))))) [2]
  proof
    let s be (A->bool)->bool;
    assume !(k:A->bool).
               (k:A->bool) IN (s:(A->bool)->bool)
               ==> (FINITE:(A->bool)->bool) (k:A->bool) [3];
    assume (FINITE:((A->bool)->bool)->bool) (s:(A->bool)->bool) [4];
    !(s:A->bool) (t:A->bool).
        (FINITE:(A->bool)->bool) (s:A->bool) /\
        (FINITE:(A->bool)->bool) (t:A->bool) /\
        (DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool) (t:A->bool)
        ==> (real_of_num:num->real)((CARD:(A->bool)->num)
                                   ((s:A->bool) UNION (t:A->bool))) =
            (real_add:real->real->real)
            ((real_of_num:num->real)((CARD:(A->bool)->num) (s:A->bool)))
            ((real_of_num:num->real)((CARD:(A->bool)->num) (t:A->bool))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [CARD_UNION; DISJOINT; REAL_OF_NUM_ADD]),4,3;
    ((!(s:A->bool) (t:A->bool).
          (FINITE:(A->bool)->bool) (s:A->bool) /\
          (FINITE:(A->bool)->bool) (t:A->bool) /\
          (DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool) (t:A->bool)
          ==> (real_of_num:num->real)((CARD:(A->bool)->num)
                                     ((s:A->bool) UNION (t:A->bool))) =
              (real_add:real->real->real)
              ((real_of_num:num->real)((CARD:(A->bool)->num)
                                      (s:A->bool)))
              ((real_of_num:num->real)((CARD:(A->bool)->num)
                                      (t:A->bool))))
     ==> (real_of_num:num->real)((CARD:(A->bool)->num)
                                ((UNIONS:((A->bool)->bool)->A->bool)
                                (s:(A->bool)->bool))) =
         (sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
         {(B:(A->bool)->bool) | (B:(A->bool)->bool) SUBSET
                                (s:(A->bool)->bool) /\
                                ~((B:(A->bool)->bool) = {})}
         (\(x:(A->bool)->bool).
              (real_mul:real->real->real)
              ((real_pow:real->num->real)
               ((real_neg:real->real) ((real_of_num:num->real)1))
              ((CARD:((A->bool)->bool)->num) (x:(A->bool)->bool) + 1))
              ((real_of_num:num->real)((CARD:(A->bool)->num)
                                      ((INTERS:((A->bool)->bool)->A->bool)
                                      (x:(A->bool)->bool))))))
    ==> (real_of_num:num->real)((CARD:(A->bool)->num)
                               ((UNIONS:((A->bool)->bool)->A->bool)
                               (s:(A->bool)->bool))) =
        (sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
        {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                               (s:(A->bool)->bool) /\
                               ~((t:(A->bool)->bool) = {})}
        (\(t:(A->bool)->bool).
             (real_mul:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             ((CARD:((A->bool)->bool)->num) (t:(A->bool)->bool) + 1))
             ((real_of_num:num->real)((CARD:(A->bool)->num)
                                     ((INTERS:((A->bool)->bool)->A->bool)
                                     (t:(A->bool)->bool))))) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN MATCH_MP_TAC),4,3,5;
    ((!(s:A->bool) (t:A->bool).
          (\(s:A->bool). (FINITE:(A->bool)->bool) (s:A->bool))
          (s:A->bool) /\
          (\(s:A->bool). (FINITE:(A->bool)->bool) (s:A->bool))
          (t:A->bool) /\
          (DISJOINT:(A->bool)->(A->bool)->bool) (s:A->bool) (t:A->bool)
          ==> (\(s:A->bool).
                   (real_of_num:num->real)((CARD:(A->bool)->num)
                                          (s:A->bool)))
              ((s:A->bool) UNION (t:A->bool)) =
              (real_add:real->real->real)
              ((\(s:A->bool).
                    (real_of_num:num->real)((CARD:(A->bool)->num)
                                           (s:A->bool)))
              (s:A->bool))
              ((\(s:A->bool).
                    (real_of_num:num->real)((CARD:(A->bool)->num)
                                           (s:A->bool)))
              (t:A->bool))) /\
     (\(s:A->bool). (FINITE:(A->bool)->bool) (s:A->bool)) {} /\
     (!(s:A->bool) (t:A->bool).
          (\(s:A->bool). (FINITE:(A->bool)->bool) (s:A->bool))
          (s:A->bool) /\
          (\(s:A->bool). (FINITE:(A->bool)->bool) (s:A->bool))
          (t:A->bool)
          ==> (\(s:A->bool). (FINITE:(A->bool)->bool) (s:A->bool))
              ((s:A->bool) INTER (t:A->bool)) /\
              (\(s:A->bool). (FINITE:(A->bool)->bool) (s:A->bool))
              ((s:A->bool) UNION (t:A->bool)) /\
              (\(s:A->bool). (FINITE:(A->bool)->bool) (s:A->bool))
              ((s:A->bool) DIFF (t:A->bool))) /\
     (FINITE:((A->bool)->bool)->bool) (s:(A->bool)->bool) /\
     (!(a:A->bool).
          (a:A->bool) IN (s:(A->bool)->bool)
          ==> (\(s:A->bool). (FINITE:(A->bool)->bool) (s:A->bool))
              (a:A->bool))
     ==> (\(s:A->bool).
              (real_of_num:num->real)((CARD:(A->bool)->num)
                                     (s:A->bool)))
         ((UNIONS:((A->bool)->bool)->A->bool) (s:(A->bool)->bool)) =
         (sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
         {(B:(A->bool)->bool) | (B:(A->bool)->bool) SUBSET
                                (s:(A->bool)->bool) /\
                                ~((B:(A->bool)->bool) = {})}
         (\(B:(A->bool)->bool).
              (real_mul:real->real->real)
              ((real_pow:real->num->real)
               ((real_neg:real->real) ((real_of_num:num->real)1))
              ((CARD:((A->bool)->bool)->num) (B:(A->bool)->bool) + 1))
              ((\(s:A->bool).
                    (real_of_num:num->real)((CARD:(A->bool)->num)
                                           (s:A->bool)))
              ((INTERS:((A->bool)->bool)->A->bool) (B:(A->bool)->bool)))))
    ==> (real_of_num:num->real)((CARD:(A->bool)->num)
                               ((UNIONS:((A->bool)->bool)->A->bool)
                               (s:(A->bool)->bool))) =
        (sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
        {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                               (s:(A->bool)->bool) /\
                               ~((t:(A->bool)->bool) = {})}
        (\(t:(A->bool)->bool).
             (real_mul:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             ((CARD:((A->bool)->bool)->num) (t:(A->bool)->bool) + 1))
             ((real_of_num:num->real)((CARD:(A->bool)->num)
                                     ((INTERS:((A->bool)->bool)->A->bool)
                                     (t:(A->bool)->bool))))) [7]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [FINITE_INTER; FINITE_UNION; FINITE_DIFF; FINITE_EMPTY])),4,3,6;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\s:A->bool. FINITE s";
     parse_term "\\s:A->bool. &(CARD s)";
     parse_term "s:(A->bool)->bool"] INCLUSION_EXCLUSION_REAL_RESTRICTED)),4,3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A more conventional form.                                                 *)
(* ------------------------------------------------------------------------- *)

let INCLUSION_EXCLUSION_USUAL = Miz3_inline.prove
 (`!s:(A->bool)->bool.
        FINITE s /\ (!k. k IN s ==> FINITE k)
        ==> &(CARD(UNIONS s)) =
                sum (1..CARD s) (\n. (-- &1) pow (n + 1) *
                                     sum {t | t SUBSET s /\ t HAS_SIZE n}
                                         (\t. &(CARD(INTERS t))))`,
  ("@binding:100/inclusion_exclusion.ml:201:4:INCLUSION_EXCLUSION_USUAL:0", {miz|!(s:(A->bool)->bool).
    (FINITE:((A->bool)->bool)->bool) (s:(A->bool)->bool) /\
    (!(k:A->bool).
         (k:A->bool) IN (s:(A->bool)->bool)
         ==> (FINITE:(A->bool)->bool) (k:A->bool))
    ==> (real_of_num:num->real)((CARD:(A->bool)->num)
                               ((UNIONS:((A->bool)->bool)->A->bool)
                               (s:(A->bool)->bool))) =
        (sum:(num->bool)->(num->real)->real)
        (1..(CARD:((A->bool)->bool)->num) (s:(A->bool)->bool))
        (\(n:num).
             (real_mul:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             ((n:num) + 1))
             ((sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
              {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                                     (s:(A->bool)->bool) /\
                                     (t:(A->bool)->bool) HAS_SIZE
                                     (n:num)}
             (\(t:(A->bool)->bool).
                  (real_of_num:num->real)((CARD:(A->bool)->num)
                                         ((INTERS:((A->bool)->bool)->A->bool)
                                         (t:(A->bool)->bool)))))) [1]
proof
  !(s:(A->bool)->bool).
      (!(k:A->bool).
           (k:A->bool) IN (s:(A->bool)->bool)
           ==> (FINITE:(A->bool)->bool) (k:A->bool))
      ==> (FINITE:((A->bool)->bool)->bool) (s:(A->bool)->bool)
      ==> (real_of_num:num->real)((CARD:(A->bool)->num)
                                 ((UNIONS:((A->bool)->bool)->A->bool)
                                 (s:(A->bool)->bool))) =
          (sum:(num->bool)->(num->real)->real)
          (1..(CARD:((A->bool)->bool)->num) (s:(A->bool)->bool))
          (\(n:num).
               (real_mul:real->real->real)
               ((real_pow:real->num->real)
                ((real_neg:real->real) ((real_of_num:num->real)1))
               ((n:num) + 1))
               ((sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
                {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                                       (s:(A->bool)->bool) /\
                                       (t:(A->bool)->bool) HAS_SIZE
                                       (n:num)}
               (\(t:(A->bool)->bool).
                    (real_of_num:num->real)((CARD:(A->bool)->num)
                                           ((INTERS:((A->bool)->bool)->A->bool)
                                           (t:(A->bool)->bool)))))) [2]
  proof
    let s be (A->bool)->bool;
    assume !(k:A->bool).
               (k:A->bool) IN (s:(A->bool)->bool)
               ==> (FINITE:(A->bool)->bool) (k:A->bool) [3];
    assume (FINITE:((A->bool)->bool)->bool) (s:(A->bool)->bool) [4];
    !(x:num).
        (?(x':(A->bool)->bool).
             (x:num) =
             (CARD:((A->bool)->bool)->num) (x':(A->bool)->bool) /\
             (x':(A->bool)->bool) SUBSET (s:(A->bool)->bool) /\
             ~((x':(A->bool)->bool) = {})) =
        (~((x:num) = 0) /\
         (x:num) <= (CARD:((A->bool)->bool)->num) (s:(A->bool)->bool)) [5] by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC
  [CHOOSE_SUBSET; CARD_SUBSET; FINITE_SUBSET; CARD_EQ_0; HAS_SIZE]),4,3;
    !(x:num).
        (?(x':(A->bool)->bool).
             (x:num) =
             (CARD:((A->bool)->bool)->num) (x':(A->bool)->bool) /\
             (x':(A->bool)->bool) SUBSET (s:(A->bool)->bool) /\
             ~((x':(A->bool)->bool) = {})) =
        (1 <= (x:num) /\
         (x:num) <= (CARD:((A->bool)->bool)->num) (s:(A->bool)->bool)) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "1 <= a <=> ~(a = 0)")]),4,3,5;
    !(x:num).
        ((x:num) IN
         (IMAGE:(((A->bool)->bool)->num)->(((A->bool)->bool)->bool)->num->bool)
         (CARD:((A->bool)->bool)->num)
         {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                                (s:(A->bool)->bool) /\
                                ~((t:(A->bool)->bool) = {})}) =
        ((x:num) IN
         1..(CARD:((A->bool)->bool)->num) (s:(A->bool)->bool)) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_IMAGE; IN_NUMSEG; IN_ELIM_THM]),4,3,6;
    (IMAGE:(((A->bool)->bool)->num)->(((A->bool)->bool)->bool)->num->bool)
    (CARD:((A->bool)->bool)->num)
    {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                           (s:(A->bool)->bool) /\
                           ~((t:(A->bool)->bool) = {})} =
    1..(CARD:((A->bool)->bool)->num) (s:(A->bool)->bool) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC I [EXTENSION]),4,3,7;
    !(n:num).
        (n:num) IN 1..(CARD:((A->bool)->bool)->num) (s:(A->bool)->bool)
        ==> (\(x:num).
                 (sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
                 {(x':(A->bool)->bool) | (x':(A->bool)->bool) IN
                                         {(t:(A->bool)->bool) | 
                                         (t:(A->bool)->bool) SUBSET
                                         (s:(A->bool)->bool) /\
                                         ~((t:(A->bool)->bool) = {})} /\
                                         (CARD:((A->bool)->bool)->num)
                                         (x':(A->bool)->bool) =
                                         (x:num)}
                 (\(x':(A->bool)->bool).
                      (real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_neg:real->real)
                       ((real_of_num:num->real)1))
                      ((x:num) + 1))
                      ((real_of_num:num->real)((CARD:(A->bool)->num)
                                              ((INTERS:((A->bool)->bool)->A->bool)
                                              (x':(A->bool)->bool))))))
            (n:num) =
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 ((n:num) + 1))
                 ((sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
                  {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                                         (s:(A->bool)->bool) /\
                                         (t:(A->bool)->bool) HAS_SIZE
                                         (n:num)}
                 (\(t:(A->bool)->bool).
                      (real_of_num:num->real)((CARD:(A->bool)->num)
                                             ((INTERS:((A->bool)->bool)->A->bool)
                                             (t:(A->bool)->bool))))))
            (n:num) [9]
    proof
      let n be num;
      (n:num) <= (CARD:((A->bool)->bool)->num) (s:(A->bool)->bool)
      ==> 1 <= (n:num)
      ==> (sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
          {(x:(A->bool)->bool) | (x:(A->bool)->bool) IN
                                 {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                                                        (s:(A->bool)->bool) /\
                                                        ~((t:(A->bool)->bool) =
                                                          {})} /\
                                 (CARD:((A->bool)->bool)->num)
                                 (x:(A->bool)->bool) =
                                 (n:num)}
          (\(x:(A->bool)->bool).
               (real_mul:real->real->real)
               ((real_pow:real->num->real)
                ((real_neg:real->real) ((real_of_num:num->real)1))
               ((n:num) + 1))
               ((real_of_num:num->real)((CARD:(A->bool)->num)
                                       ((INTERS:((A->bool)->bool)->A->bool)
                                       (x:(A->bool)->bool))))) =
          (real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_neg:real->real) ((real_of_num:num->real)1))
          ((n:num) + 1))
          ((sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
           {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                                  (s:(A->bool)->bool) /\
                                  (t:(A->bool)->bool) HAS_SIZE (n:num)}
          (\(t:(A->bool)->bool).
               (real_of_num:num->real)((CARD:(A->bool)->num)
                                      ((INTERS:((A->bool)->bool)->A->bool)
                                      (t:(A->bool)->bool))))) [10]
      proof
        assume (n:num) <=
               (CARD:((A->bool)->bool)->num) (s:(A->bool)->bool) [11];
        assume 1 <= (n:num) [12];
        !(x:(A->bool)->bool).
            (((x:(A->bool)->bool) SUBSET (s:(A->bool)->bool) /\
              ~((x:(A->bool)->bool) = {})) /\
             (CARD:((A->bool)->bool)->num) (x:(A->bool)->bool) =
             (n:num)) =
            ((x:(A->bool)->bool) SUBSET (s:(A->bool)->bool) /\
             (FINITE:((A->bool)->bool)->bool) (x:(A->bool)->bool) /\
             (CARD:((A->bool)->bool)->num) (x:(A->bool)->bool) =
             (n:num)) [13]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [CARD_EQ_0; ARITH_RULE (parse_term "~(1 <= 0)"); FINITE_SUBSET]),4,3,12,11;
        !(x:(A->bool)->bool).
            ((x:(A->bool)->bool) IN
             {(x:(A->bool)->bool) | ((x:(A->bool)->bool) SUBSET
                                     (s:(A->bool)->bool) /\
                                     ~((x:(A->bool)->bool) = {})) /\
                                    (CARD:((A->bool)->bool)->num)
                                    (x:(A->bool)->bool) =
                                    (n:num)}) =
            ((x:(A->bool)->bool) IN
             {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                                    (s:(A->bool)->bool) /\
                                    (FINITE:((A->bool)->bool)->bool)
                                    (t:(A->bool)->bool) /\
                                    (CARD:((A->bool)->bool)->num)
                                    (t:(A->bool)->bool) =
                                    (n:num)}) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),4,3,12,11,13;
        {(x:(A->bool)->bool) | ((x:(A->bool)->bool) SUBSET
                                (s:(A->bool)->bool) /\
                                ~((x:(A->bool)->bool) = {})) /\
                               (CARD:((A->bool)->bool)->num)
                               (x:(A->bool)->bool) =
                               (n:num)} =
        {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                               (s:(A->bool)->bool) /\
                               (FINITE:((A->bool)->bool)->bool)
                               (t:(A->bool)->bool) /\
                               (CARD:((A->bool)->bool)->num)
                               (t:(A->bool)->bool) =
                               (n:num)} [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (GEN_REWRITE_TAC I [EXTENSION]),4,3,12,11,14;
        {(x:(A->bool)->bool) | (x:(A->bool)->bool) IN
                               {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                                                      (s:(A->bool)->bool) /\
                                                      ~((t:(A->bool)->bool) =
                                                        {})} /\
                               (CARD:((A->bool)->bool)->num)
                               (x:(A->bool)->bool) =
                               (n:num)} =
        {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                               (s:(A->bool)->bool) /\
                               (t:(A->bool)->bool) HAS_SIZE (n:num)} [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; HAS_SIZE]),4,3,12,11,15;
        (sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
        {(x:(A->bool)->bool) | (x:(A->bool)->bool) IN
                               {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                                                      (s:(A->bool)->bool) /\
                                                      ~((t:(A->bool)->bool) =
                                                        {})} /\
                               (CARD:((A->bool)->bool)->num)
                               (x:(A->bool)->bool) =
                               (n:num)} =
        (sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
        {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                               (s:(A->bool)->bool) /\
                               (t:(A->bool)->bool) HAS_SIZE (n:num)} [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),4,3,12,11,16;
        (sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
        {(x:(A->bool)->bool) | (x:(A->bool)->bool) IN
                               {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                                                      (s:(A->bool)->bool) /\
                                                      ~((t:(A->bool)->bool) =
                                                        {})} /\
                               (CARD:((A->bool)->bool)->num)
                               (x:(A->bool)->bool) =
                               (n:num)}
        (\(x:(A->bool)->bool).
             (real_of_num:num->real)((CARD:(A->bool)->num)
                                    ((INTERS:((A->bool)->bool)->A->bool)
                                    (x:(A->bool)->bool)))) =
        (sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
        {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                               (s:(A->bool)->bool) /\
                               (t:(A->bool)->bool) HAS_SIZE (n:num)}
        (\(t:(A->bool)->bool).
             (real_of_num:num->real)((CARD:(A->bool)->num)
                                    ((INTERS:((A->bool)->bool)->A->bool)
                                    (t:(A->bool)->bool)))) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_THM_TAC),4,3,12,11,17;
        (real_mul:real->real->real)
        ((real_pow:real->num->real)
         ((real_neg:real->real) ((real_of_num:num->real)1))
        ((n:num) + 1))
        ((sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
         {(x:(A->bool)->bool) | (x:(A->bool)->bool) IN
                                {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                                                       (s:(A->bool)->bool) /\
                                                       ~((t:(A->bool)->bool) =
                                                         {})} /\
                                (CARD:((A->bool)->bool)->num)
                                (x:(A->bool)->bool) =
                                (n:num)}
        (\(x:(A->bool)->bool).
             (real_of_num:num->real)((CARD:(A->bool)->num)
                                    ((INTERS:((A->bool)->bool)->A->bool)
                                    (x:(A->bool)->bool))))) =
        (real_mul:real->real->real)
        ((real_pow:real->num->real)
         ((real_neg:real->real) ((real_of_num:num->real)1))
        ((n:num) + 1))
        ((sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
         {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                                (s:(A->bool)->bool) /\
                                (t:(A->bool)->bool) HAS_SIZE (n:num)}
        (\(t:(A->bool)->bool).
             (real_of_num:num->real)((CARD:(A->bool)->num)
                                    ((INTERS:((A->bool)->bool)->A->bool)
                                    (t:(A->bool)->bool))))) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (AP_TERM_TAC),4,3,12,11,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [SUM_LMUL]),4,3,12,11,19;
      1 <= (n:num) /\
      (n:num) <= (CARD:((A->bool)->bool)->num) (s:(A->bool)->bool)
      ==> (sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
          {(x:(A->bool)->bool) | (x:(A->bool)->bool) IN
                                 {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                                                        (s:(A->bool)->bool) /\
                                                        ~((t:(A->bool)->bool) =
                                                          {})} /\
                                 (CARD:((A->bool)->bool)->num)
                                 (x:(A->bool)->bool) =
                                 (n:num)}
          (\(x:(A->bool)->bool).
               (real_mul:real->real->real)
               ((real_pow:real->num->real)
                ((real_neg:real->real) ((real_of_num:num->real)1))
               ((n:num) + 1))
               ((real_of_num:num->real)((CARD:(A->bool)->num)
                                       ((INTERS:((A->bool)->bool)->A->bool)
                                       (x:(A->bool)->bool))))) =
          (real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_neg:real->real) ((real_of_num:num->real)1))
          ((n:num) + 1))
          ((sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
           {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                                  (s:(A->bool)->bool) /\
                                  (t:(A->bool)->bool) HAS_SIZE (n:num)}
          (\(t:(A->bool)->bool).
               (real_of_num:num->real)((CARD:(A->bool)->num)
                                      ((INTERS:((A->bool)->bool)->A->bool)
                                      (t:(A->bool)->bool))))) [20]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,3,10;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_NUMSEG])),4,3,20;
    !(x:num).
        (x:num) IN 1..(CARD:((A->bool)->bool)->num) (s:(A->bool)->bool)
        ==> (\(x:num).
                 (sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
                 {(x':(A->bool)->bool) | (x':(A->bool)->bool) IN
                                         {(t:(A->bool)->bool) | 
                                         (t:(A->bool)->bool) SUBSET
                                         (s:(A->bool)->bool) /\
                                         ~((t:(A->bool)->bool) = {})} /\
                                         (CARD:((A->bool)->bool)->num)
                                         (x':(A->bool)->bool) =
                                         (x:num)}
                 (\(x':(A->bool)->bool).
                      (real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_neg:real->real)
                       ((real_of_num:num->real)1))
                      ((x:num) + 1))
                      ((real_of_num:num->real)((CARD:(A->bool)->num)
                                              ((INTERS:((A->bool)->bool)->A->bool)
                                              (x':(A->bool)->bool))))))
            (x:num) =
            (\(n:num).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 ((n:num) + 1))
                 ((sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
                  {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                                         (s:(A->bool)->bool) /\
                                         (t:(A->bool)->bool) HAS_SIZE
                                         (n:num)}
                 (\(t:(A->bool)->bool).
                      (real_of_num:num->real)((CARD:(A->bool)->num)
                                             ((INTERS:((A->bool)->bool)->A->bool)
                                             (t:(A->bool)->bool))))))
            (x:num) [21]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "n:num"))),4,3,9;
    (sum:(num->bool)->(num->real)->real)
    (1..(CARD:((A->bool)->bool)->num) (s:(A->bool)->bool))
    (\(x:num).
         (sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
         {(x':(A->bool)->bool) | (x':(A->bool)->bool) IN
                                 {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                                                        (s:(A->bool)->bool) /\
                                                        ~((t:(A->bool)->bool) =
                                                         {})} /\
                                 (CARD:((A->bool)->bool)->num)
                                 (x':(A->bool)->bool) =
                                 (x:num)}
         (\(x':(A->bool)->bool).
              (real_mul:real->real->real)
              ((real_pow:real->num->real)
               ((real_neg:real->real) ((real_of_num:num->real)1))
              ((x:num) + 1))
              ((real_of_num:num->real)((CARD:(A->bool)->num)
                                      ((INTERS:((A->bool)->bool)->A->bool)
                                      (x':(A->bool)->bool)))))) =
    (sum:(num->bool)->(num->real)->real)
    (1..(CARD:((A->bool)->bool)->num) (s:(A->bool)->bool))
    (\(n:num).
         (real_mul:real->real->real)
         ((real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
         ((n:num) + 1))
         ((sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
          {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                                 (s:(A->bool)->bool) /\
                                 (t:(A->bool)->bool) HAS_SIZE (n:num)}
         (\(t:(A->bool)->bool).
              (real_of_num:num->real)((CARD:(A->bool)->num)
                                     ((INTERS:((A->bool)->bool)->A->bool)
                                     (t:(A->bool)->bool)))))) [22]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUM_EQ),4,3,21;
    ((((/\) :bool->bool->bool)
    ((((=) :(num->bool)->(num->bool)->bool)
      (((IMAGE :(((A->bool)->bool)->num)->(((A->bool)->bool)->bool)->num->bool)
        (CARD :((A->bool)->bool)->num))
       ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
        (\(v :(A->bool)->bool).
         (((?) :(((A->bool)->bool)->bool)->bool)
          (\(t :(A->bool)->bool).
           ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
              (v :(A->bool)->bool))
             ((((/\) :bool->bool->bool)
               ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
                 (t :(A->bool)->bool)) (s :(A->bool)->bool)))
              (((~) :bool->bool)
               ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
                 (t :(A->bool)->bool)) (EMPTY :(A->bool)->bool)))))
            (t :(A->bool)->bool))))))))
     ((((..) :num->num->num->bool)
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
      ((CARD :((A->bool)->bool)->num) (s :(A->bool)->bool)))))
    ((((=) :real->real->bool)
     (((sum :(num->bool)->(num->real)->real)
       ((((..) :num->num->num->bool)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
        ((CARD :((A->bool)->bool)->num) (s :(A->bool)->bool))))
      (\(x :num).
       (((sum :(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
         ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
          (\(v :(A->bool)->bool).
           (((?) :(((A->bool)->bool)->bool)->bool)
            (\(x' :(A->bool)->bool).
             ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
                (v :(A->bool)->bool))
               ((((/\) :bool->bool->bool)
                 ((((IN) :((A->bool)->bool)->(((A->bool)->bool)->bool)->bool)
                   (x' :(A->bool)->bool))
                  ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
                   (\(v :(A->bool)->bool).
                    (((?) :(((A->bool)->bool)->bool)->bool)
                     (\(t :(A->bool)->bool).
                      ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
                         (v :(A->bool)->bool))
                        ((((/\) :bool->bool->bool)
                          ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
                            (t :(A->bool)->bool)) (s :(A->bool)->bool)))
                         (((~) :bool->bool)
                          ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
                            (t :(A->bool)->bool))
                           (EMPTY :(A->bool)->bool)))))
                       (t :(A->bool)->bool))))))))
                ((((=) :num->num->bool)
                  ((CARD :((A->bool)->bool)->num)
                   (x' :(A->bool)->bool))) (x :num))))
              (x' :(A->bool)->bool)))))))
        (\(x' :(A->bool)->bool).
         (((real_mul :real->real->real)
           (((real_pow :real->num->real)
             ((real_neg :real->real)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((((+) :num->num->num) (x :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((real_of_num :num->real)
           ((CARD :(A->bool)->num)
            ((INTERS :((A->bool)->bool)->A->bool)
             (x' :(A->bool)->bool))))))))))
    (((sum :(num->bool)->(num->real)->real)
      ((((..) :num->num->num->bool)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
       ((CARD :((A->bool)->bool)->num) (s :(A->bool)->bool))))
     (\(n :num).
      (((real_mul :real->real->real)
        (((real_pow :real->num->real)
          ((real_neg :real->real)
           ((real_of_num :num->real)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((((+) :num->num->num) (n :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       (((sum :(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
         ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
          (\(v :(A->bool)->bool).
           (((?) :(((A->bool)->bool)->bool)->bool)
            (\(t :(A->bool)->bool).
             ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
                (v :(A->bool)->bool))
               ((((/\) :bool->bool->bool)
                 ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
                   (t :(A->bool)->bool)) (s :(A->bool)->bool)))
                ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
                  (t :(A->bool)->bool)) (n :num))))
              (t :(A->bool)->bool)))))))
        (\(t :(A->bool)->bool).
         ((real_of_num :num->real)
          ((CARD :(A->bool)->num)
           ((INTERS :((A->bool)->bool)->A->bool) (t :(A->bool)->bool))))))))))) [23]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,8,22;
    ((((=) :real->real->bool)
      (((sum :(num->bool)->(num->real)->real)
        (((IMAGE :(((A->bool)->bool)->num)->(((A->bool)->bool)->bool)->num->bool)
          (CARD :((A->bool)->bool)->num))
         ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
          (\(v :(A->bool)->bool).
           (((?) :(((A->bool)->bool)->bool)->bool)
            (\(t :(A->bool)->bool).
             ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
                (v :(A->bool)->bool))
               ((((/\) :bool->bool->bool)
                 ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
                   (t :(A->bool)->bool)) (s :(A->bool)->bool)))
                (((~) :bool->bool)
                 ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
                   (t :(A->bool)->bool)) (EMPTY :(A->bool)->bool)))))
              (t :(A->bool)->bool))))))))
       (\(x :num).
        (((sum :(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
          ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
           (\(v :(A->bool)->bool).
            (((?) :(((A->bool)->bool)->bool)->bool)
             (\(x' :(A->bool)->bool).
              ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
                 (v :(A->bool)->bool))
                ((((/\) :bool->bool->bool)
                  ((((IN) :((A->bool)->bool)->(((A->bool)->bool)->bool)->bool)
                    (x' :(A->bool)->bool))
                   ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
                    (\(v :(A->bool)->bool).
                     (((?) :(((A->bool)->bool)->bool)->bool)
                      (\(t :(A->bool)->bool).
                       ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
                          (v :(A->bool)->bool))
                         ((((/\) :bool->bool->bool)
                           ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
                             (t :(A->bool)->bool))
                            (s :(A->bool)->bool)))
                          (((~) :bool->bool)
                           ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
                             (t :(A->bool)->bool))
                            (EMPTY :(A->bool)->bool)))))
                        (t :(A->bool)->bool))))))))
                 ((((=) :num->num->bool)
                   ((CARD :((A->bool)->bool)->num)
                    (x' :(A->bool)->bool))) (x :num))))
               (x' :(A->bool)->bool)))))))
         (\(x' :(A->bool)->bool).
          (((real_mul :real->real->real)
            (((real_pow :real->num->real)
              ((real_neg :real->real)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((((+) :num->num->num) (x :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((real_of_num :num->real)
            ((CARD :(A->bool)->num)
             ((INTERS :((A->bool)->bool)->A->bool)
              (x' :(A->bool)->bool))))))))))
     (((sum :(num->bool)->(num->real)->real)
       ((((..) :num->num->num->bool)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
        ((CARD :((A->bool)->bool)->num) (s :(A->bool)->bool))))
      (\(n :num).
       (((real_mul :real->real->real)
         (((real_pow :real->num->real)
           ((real_neg :real->real)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((((+) :num->num->num) (n :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        (((sum :(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
          ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
           (\(v :(A->bool)->bool).
            (((?) :(((A->bool)->bool)->bool)->bool)
             (\(t :(A->bool)->bool).
              ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
                 (v :(A->bool)->bool))
                ((((/\) :bool->bool->bool)
                  ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
                    (t :(A->bool)->bool)) (s :(A->bool)->bool)))
                 ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
                   (t :(A->bool)->bool)) (n :num))))
               (t :(A->bool)->bool)))))))
         (\(t :(A->bool)->bool).
          ((real_of_num :num->real)
           ((CARD :(A->bool)->num)
            ((INTERS :((A->bool)->bool)->A->bool) (t :(A->bool)->bool)))))))))) [24]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC
  (MESON [] (parse_term "s = t /\\ sum t f = sum t g ==> sum s f = sum t g"))),4,3,23;
    ((((==>) :bool->bool->bool)
      ((((=) :real->real->bool)
        (((sum :(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
          ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
           (\(v :(A->bool)->bool).
            (((?) :(((A->bool)->bool)->bool)->bool)
             (\(t :(A->bool)->bool).
              ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
                 (v :(A->bool)->bool))
                ((((/\) :bool->bool->bool)
                  ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
                    (t :(A->bool)->bool)) (s :(A->bool)->bool)))
                 (((~) :bool->bool)
                  ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
                    (t :(A->bool)->bool)) (EMPTY :(A->bool)->bool)))))
               (t :(A->bool)->bool)))))))
         (\(t :(A->bool)->bool).
          (((real_mul :real->real->real)
            (((real_pow :real->num->real)
              ((real_neg :real->real)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((((+) :num->num->num)
               ((CARD :((A->bool)->bool)->num) (t :(A->bool)->bool)))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((real_of_num :num->real)
            ((CARD :(A->bool)->num)
             ((INTERS :((A->bool)->bool)->A->bool)
              (t :(A->bool)->bool))))))))
       (((sum :(num->bool)->(num->real)->real)
         (((IMAGE :(((A->bool)->bool)->num)->(((A->bool)->bool)->bool)->num->bool)
           (CARD :((A->bool)->bool)->num))
          ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
           (\(v :(A->bool)->bool).
            (((?) :(((A->bool)->bool)->bool)->bool)
             (\(t :(A->bool)->bool).
              ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
                 (v :(A->bool)->bool))
                ((((/\) :bool->bool->bool)
                  ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
                    (t :(A->bool)->bool)) (s :(A->bool)->bool)))
                 (((~) :bool->bool)
                  ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
                    (t :(A->bool)->bool)) (EMPTY :(A->bool)->bool)))))
               (t :(A->bool)->bool))))))))
        (\(x :num).
         (((sum :(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
           ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
            (\(v :(A->bool)->bool).
             (((?) :(((A->bool)->bool)->bool)->bool)
              (\(x' :(A->bool)->bool).
               ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
                  (v :(A->bool)->bool))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :((A->bool)->bool)->(((A->bool)->bool)->bool)->bool)
                     (x' :(A->bool)->bool))
                    ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
                     (\(v :(A->bool)->bool).
                      (((?) :(((A->bool)->bool)->bool)->bool)
                       (\(t :(A->bool)->bool).
                        ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
                           (v :(A->bool)->bool))
                          ((((/\) :bool->bool->bool)
                            ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
                              (t :(A->bool)->bool))
                             (s :(A->bool)->bool)))
                           (((~) :bool->bool)
                            ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
                              (t :(A->bool)->bool))
                             (EMPTY :(A->bool)->bool)))))
                         (t :(A->bool)->bool))))))))
                  ((((=) :num->num->bool)
                    ((CARD :((A->bool)->bool)->num)
                     (x' :(A->bool)->bool))) (x :num))))
                (x' :(A->bool)->bool)))))))
          (\(x' :(A->bool)->bool).
           (((real_mul :real->real->real)
             (((real_pow :real->num->real)
               ((real_neg :real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((((+) :num->num->num) (x :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((real_of_num :num->real)
             ((CARD :(A->bool)->num)
              ((INTERS :((A->bool)->bool)->A->bool)
               (x' :(A->bool)->bool)))))))))))
     ((((=) :real->real->bool)
       (((sum :(num->bool)->(num->real)->real)
         (((IMAGE :(((A->bool)->bool)->num)->(((A->bool)->bool)->bool)->num->bool)
           (CARD :((A->bool)->bool)->num))
          ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
           (\(v :(A->bool)->bool).
            (((?) :(((A->bool)->bool)->bool)->bool)
             (\(t :(A->bool)->bool).
              ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
                 (v :(A->bool)->bool))
                ((((/\) :bool->bool->bool)
                  ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
                    (t :(A->bool)->bool)) (s :(A->bool)->bool)))
                 (((~) :bool->bool)
                  ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
                    (t :(A->bool)->bool)) (EMPTY :(A->bool)->bool)))))
               (t :(A->bool)->bool))))))))
        (\(x :num).
         (((sum :(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
           ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
            (\(v :(A->bool)->bool).
             (((?) :(((A->bool)->bool)->bool)->bool)
              (\(x' :(A->bool)->bool).
               ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
                  (v :(A->bool)->bool))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :((A->bool)->bool)->(((A->bool)->bool)->bool)->bool)
                     (x' :(A->bool)->bool))
                    ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
                     (\(v :(A->bool)->bool).
                      (((?) :(((A->bool)->bool)->bool)->bool)
                       (\(t :(A->bool)->bool).
                        ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
                           (v :(A->bool)->bool))
                          ((((/\) :bool->bool->bool)
                            ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
                              (t :(A->bool)->bool))
                             (s :(A->bool)->bool)))
                           (((~) :bool->bool)
                            ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
                              (t :(A->bool)->bool))
                             (EMPTY :(A->bool)->bool)))))
                         (t :(A->bool)->bool))))))))
                  ((((=) :num->num->bool)
                    ((CARD :((A->bool)->bool)->num)
                     (x' :(A->bool)->bool))) (x :num))))
                (x' :(A->bool)->bool)))))))
          (\(x' :(A->bool)->bool).
           (((real_mul :real->real->real)
             (((real_pow :real->num->real)
               ((real_neg :real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((((+) :num->num->num) (x :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((real_of_num :num->real)
             ((CARD :(A->bool)->num)
              ((INTERS :((A->bool)->bool)->A->bool)
               (x' :(A->bool)->bool))))))))))
      (((sum :(num->bool)->(num->real)->real)
        ((((..) :num->num->num->bool)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
         ((CARD :((A->bool)->bool)->num) (s :(A->bool)->bool))))
       (\(n :num).
        (((real_mul :real->real->real)
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((+) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         (((sum :(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
           ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
            (\(v :(A->bool)->bool).
             (((?) :(((A->bool)->bool)->bool)->bool)
              (\(t :(A->bool)->bool).
               ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
                  (v :(A->bool)->bool))
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
                     (t :(A->bool)->bool)) (s :(A->bool)->bool)))
                  ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
                    (t :(A->bool)->bool)) (n :num))))
                (t :(A->bool)->bool)))))))
          (\(t :(A->bool)->bool).
           ((real_of_num :num->real)
            ((CARD :(A->bool)->num)
             ((INTERS :((A->bool)->bool)->A->bool)
              (t :(A->bool)->bool))))))))))) [25]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN SUBST1_TAC),4,3,24;
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        ((FINITE :(((A->bool)->bool)->bool)->bool)
         ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
          (\(v :(A->bool)->bool).
           (((?) :(((A->bool)->bool)->bool)->bool)
            (\(t :(A->bool)->bool).
             ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
                (v :(A->bool)->bool))
               ((((/\) :bool->bool->bool)
                 ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
                   (t :(A->bool)->bool)) (s :(A->bool)->bool)))
                (((~) :bool->bool)
                 ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
                   (t :(A->bool)->bool)) (EMPTY :(A->bool)->bool)))))
              (t :(A->bool)->bool))))))))
       ((((=) :real->real->bool)
         (((sum :(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
           ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
            (\(v :(A->bool)->bool).
             (((?) :(((A->bool)->bool)->bool)->bool)
              (\(t :(A->bool)->bool).
               ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
                  (v :(A->bool)->bool))
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
                     (t :(A->bool)->bool)) (s :(A->bool)->bool)))
                  (((~) :bool->bool)
                   ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
                     (t :(A->bool)->bool)) (EMPTY :(A->bool)->bool)))))
                (t :(A->bool)->bool)))))))
          (\(t :(A->bool)->bool).
           (((real_mul :real->real->real)
             (((real_pow :real->num->real)
               ((real_neg :real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((((+) :num->num->num)
                ((CARD :((A->bool)->bool)->num) (t :(A->bool)->bool)))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((real_of_num :num->real)
             ((CARD :(A->bool)->num)
              ((INTERS :((A->bool)->bool)->A->bool)
               (t :(A->bool)->bool))))))))
        (((sum :(num->bool)->(num->real)->real)
          (((IMAGE :(((A->bool)->bool)->num)->(((A->bool)->bool)->bool)->num->bool)
            (CARD :((A->bool)->bool)->num))
           ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
            (\(v :(A->bool)->bool).
             (((?) :(((A->bool)->bool)->bool)->bool)
              (\(t :(A->bool)->bool).
               ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
                  (v :(A->bool)->bool))
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
                     (t :(A->bool)->bool)) (s :(A->bool)->bool)))
                  (((~) :bool->bool)
                   ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
                     (t :(A->bool)->bool)) (EMPTY :(A->bool)->bool)))))
                (t :(A->bool)->bool))))))))
         (\(y :num).
          (((sum :(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
            ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
             (\(v :(A->bool)->bool).
              (((?) :(((A->bool)->bool)->bool)->bool)
               (\(x :(A->bool)->bool).
                ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
                   (v :(A->bool)->bool))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :((A->bool)->bool)->(((A->bool)->bool)->bool)->bool)
                      (x :(A->bool)->bool))
                     ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
                      (\(v :(A->bool)->bool).
                       (((?) :(((A->bool)->bool)->bool)->bool)
                        (\(t :(A->bool)->bool).
                         ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
                            (v :(A->bool)->bool))
                           ((((/\) :bool->bool->bool)
                             ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
                               (t :(A->bool)->bool))
                              (s :(A->bool)->bool)))
                            (((~) :bool->bool)
                             ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
                               (t :(A->bool)->bool))
                              (EMPTY :(A->bool)->bool)))))
                          (t :(A->bool)->bool))))))))
                   ((((=) :num->num->bool)
                     ((CARD :((A->bool)->bool)->num)
                      (x :(A->bool)->bool))) (y :num))))
                 (x :(A->bool)->bool)))))))
           (\(t :(A->bool)->bool).
            (((real_mul :real->real->real)
              (((real_pow :real->num->real)
                ((real_neg :real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((((+) :num->num->num)
                 ((CARD :((A->bool)->bool)->num) (t :(A->bool)->bool)))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((real_of_num :num->real)
              ((CARD :(A->bool)->num)
               ((INTERS :((A->bool)->bool)->A->bool)
                (t :(A->bool)->bool))))))))))))
     ((((=) :real->real->bool)
       (((sum :(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
         ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
          (\(v :(A->bool)->bool).
           (((?) :(((A->bool)->bool)->bool)->bool)
            (\(t :(A->bool)->bool).
             ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
                (v :(A->bool)->bool))
               ((((/\) :bool->bool->bool)
                 ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
                   (t :(A->bool)->bool)) (s :(A->bool)->bool)))
                (((~) :bool->bool)
                 ((((=) :((A->bool)->bool)->((A->bool)->bool)->bool)
                   (t :(A->bool)->bool)) (EMPTY :(A->bool)->bool)))))
              (t :(A->bool)->bool)))))))
        (\(t :(A->bool)->bool).
         (((real_mul :real->real->real)
           (((real_pow :real->num->real)
             ((real_neg :real->real)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((((+) :num->num->num)
              ((CARD :((A->bool)->bool)->num) (t :(A->bool)->bool)))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((real_of_num :num->real)
           ((CARD :(A->bool)->num)
            ((INTERS :((A->bool)->bool)->A->bool) (t :(A->bool)->bool))))))))
      (((sum :(num->bool)->(num->real)->real)
        ((((..) :num->num->num->bool)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
         ((CARD :((A->bool)->bool)->num) (s :(A->bool)->bool))))
       (\(n :num).
        (((real_mul :real->real->real)
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((+) :num->num->num) (n :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         (((sum :(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
           ((GSPEC :(((A->bool)->bool)->bool)->((A->bool)->bool)->bool)
            (\(v :(A->bool)->bool).
             (((?) :(((A->bool)->bool)->bool)->bool)
              (\(t :(A->bool)->bool).
               ((((SETSPEC :((A->bool)->bool)->bool->((A->bool)->bool)->bool)
                  (v :(A->bool)->bool))
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
                     (t :(A->bool)->bool)) (s :(A->bool)->bool)))
                  ((((HAS_SIZE) :((A->bool)->bool)->num->bool)
                    (t :(A->bool)->bool)) (n :num))))
                (t :(A->bool)->bool)))))))
          (\(t :(A->bool)->bool).
           ((real_of_num :num->real)
            ((CARD :(A->bool)->num)
             ((INTERS :((A->bool)->bool)->A->bool)
              (t :(A->bool)->bool))))))))))) [26]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [Miz3_import_facts.get
     "@binding:100/inclusion_exclusion.ml:16:4:FINITE_SUBSETS_RESTRICT:0"]),4,3,25;
    (sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
    {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                           (s:(A->bool)->bool) /\
                           ~((t:(A->bool)->bool) = {})}
    (\(t:(A->bool)->bool).
         (real_mul:real->real->real)
         ((real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
         ((CARD:((A->bool)->bool)->num) (t:(A->bool)->bool) + 1))
         ((real_of_num:num->real)((CARD:(A->bool)->num)
                                 ((INTERS:((A->bool)->bool)->A->bool)
                                 (t:(A->bool)->bool))))) =
    (sum:(num->bool)->(num->real)->real)
    (1..(CARD:((A->bool)->bool)->num) (s:(A->bool)->bool))
    (\(n:num).
         (real_mul:real->real->real)
         ((real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
         ((n:num) + 1))
         ((sum:(((A->bool)->bool)->bool)->(((A->bool)->bool)->real)->real)
          {(t:(A->bool)->bool) | (t:(A->bool)->bool) SUBSET
                                 (s:(A->bool)->bool) /\
                                 (t:(A->bool)->bool) HAS_SIZE (n:num)}
         (\(t:(A->bool)->bool).
              (real_of_num:num->real)((CARD:(A->bool)->num)
                                     ((INTERS:((A->bool)->bool)->A->bool)
                                     (t:(A->bool)->bool)))))) [27]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (W
  ((o)
     ((o)
        ((o) MP_TAC
           (PART_MATCH ((o) lhs rand)
              (ISPEC (parse_term "CARD") SUM_IMAGE_GEN))) lhand) snd)),4,3,26;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [INCLUSION_EXCLUSION]),4,3,27;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A combinatorial lemma about subsets of a finite set.                      *)
(* ------------------------------------------------------------------------- *)

let FINITE_SUBSETS_RESTRICT = Miz3_inline.prove
 (`!s:A->bool p. FINITE s ==> FINITE {t | t SUBSET s /\ p t}`,
  ("@binding:100/inclusion_exclusion.ml:230:4:FINITE_SUBSETS_RESTRICT:0", {miz|!(s:A->bool) (p:(A->bool)->bool).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (FINITE:((A->bool)->bool)->bool)
        {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                       (p:(A->bool)->bool) (t:A->bool)} [1]
proof
  let s be A->bool;
  let p be (A->bool)->bool;
  assume (FINITE:(A->bool)->bool) (s:A->bool) [2];
  {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                 (p:(A->bool)->bool) (t:A->bool)} SUBSET
  {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool)} [3]
    by MIZ3_HOL_CONTEXT [""] (SET_TAC []),2;
  ((((/\) :bool->bool->bool)
    ((FINITE :((A->bool)->bool)->bool)
     ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
      (\(v :A->bool).
       (((?) :((A->bool)->bool)->bool)
        (\(t :A->bool).
         ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
           ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
            (s :A->bool))) (t :A->bool))))))))
   ((((SUBSET) :((A->bool)->bool)->((A->bool)->bool)->bool)
     ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
      (\(v :A->bool).
       (((?) :((A->bool)->bool)->bool)
        (\(t :A->bool).
         ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
           ((((/\) :bool->bool->bool)
             ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
              (s :A->bool))) ((p :(A->bool)->bool) (t :A->bool))))
          (t :A->bool)))))))
    ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
     (\(v :A->bool).
      (((?) :((A->bool)->bool)->bool)
       (\(t :A->bool).
        ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
          ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
           (s :A->bool))) (t :A->bool)))))))) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [FINITE_POWERSET]),2,3;
  ?(t:(A->bool)->bool).
      (FINITE:((A->bool)->bool)->bool) (t:(A->bool)->bool) /\
      {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                     (p:(A->bool)->bool) (t:A->bool)} SUBSET
      (t:(A->bool)->bool) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "{t:A->bool | t SUBSET s}")),2,4;
qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_SUBSET),2,5;
|miz}));;

let CARD_ADJUST_LEMMA = Miz3_inline.prove
 (`!f:A->B s x y.
        FINITE s /\
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
        x = y + CARD (IMAGE f s)
        ==> x = y + CARD s`,
  ("@binding:100/inclusion_exclusion.ml:236:4:CARD_ADJUST_LEMMA:0", {miz|!(f:A->B) (s:A->bool) (x:num) (y:num).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(x:A) (y:A).
         (x:A) IN (s:A->bool) /\
         (y:A) IN (s:A->bool) /\
         (f:A->B) (x:A) = (f:A->B) (y:A)
         ==> (x:A) = (y:A)) /\
    (x:num) =
    (y:num) +
    (CARD:(B->bool)->num)
    ((IMAGE:(A->B)->(A->bool)->B->bool) (f:A->B) (s:A->bool))
    ==> (x:num) = (y:num) + (CARD:(A->bool)->num) (s:A->bool) [1] by MESON_TAC [CARD_IMAGE_INJ];
|miz}));;

let CARD_SUBSETS_STEP = Miz3_inline.prove
 (`!x:A s. FINITE s /\ ~(x IN s) /\ u SUBSET s
           ==> CARD {t | t SUBSET (x INSERT s) /\ u SUBSET t /\ ODD(CARD t)} =
                 CARD {t | t SUBSET s /\ u SUBSET t /\ ODD(CARD t)} +
                 CARD {t | t SUBSET s /\ u SUBSET t /\ EVEN(CARD t)} /\
               CARD {t | t SUBSET (x INSERT s) /\ u SUBSET t /\ EVEN(CARD t)} =
                 CARD {t | t SUBSET s /\ u SUBSET t /\ EVEN(CARD t)} +
                 CARD {t | t SUBSET s /\ u SUBSET t /\ ODD(CARD t)}`,
  ("@binding:100/inclusion_exclusion.ml:244:4:CARD_SUBSETS_STEP:0", {miz|parameter u be A->bool;
(((!) :(A->bool)->bool)
 (\(x :A).
  (((!) :((A->bool)->bool)->bool)
   (\(s :A->bool).
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((FINITE :(A->bool)->bool) (s :A->bool)))
       ((((/\) :bool->bool->bool)
         (((~) :bool->bool)
          ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool))))
        ((((SUBSET) :(A->bool)->(A->bool)->bool) (u :A->bool))
         (s :A->bool)))))
     ((((/\) :bool->bool->bool)
       ((((=) :num->num->bool)
         ((CARD :((A->bool)->bool)->num)
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :((A->bool)->bool)->bool)
             (\(t :A->bool).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                 (v :A->bool))
                ((((/\) :bool->bool->bool)
                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                    (t :A->bool))
                   ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                    (s :A->bool))))
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (u :A->bool)) (t :A->bool)))
                  ((ODD :num->bool)
                   ((CARD :(A->bool)->num) (t :A->bool))))))
               (t :A->bool))))))))
        ((((+) :num->num->num)
          ((CARD :((A->bool)->bool)->num)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :((A->bool)->bool)->bool)
              (\(t :A->bool).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                  (v :A->bool))
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (t :A->bool)) (s :A->bool)))
                  ((((/\) :bool->bool->bool)
                    ((((SUBSET) :(A->bool)->(A->bool)->bool)
                      (u :A->bool)) (t :A->bool)))
                   ((ODD :num->bool)
                    ((CARD :(A->bool)->num) (t :A->bool))))))
                (t :A->bool))))))))
         ((CARD :((A->bool)->bool)->num)
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :((A->bool)->bool)->bool)
             (\(t :A->bool).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                 (v :A->bool))
                ((((/\) :bool->bool->bool)
                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                    (t :A->bool)) (s :A->bool)))
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (u :A->bool)) (t :A->bool)))
                  ((EVEN :num->bool)
                   ((CARD :(A->bool)->num) (t :A->bool))))))
               (t :A->bool))))))))))
      ((((=) :num->num->bool)
        ((CARD :((A->bool)->bool)->num)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :((A->bool)->bool)->bool)
            (\(t :A->bool).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                (v :A->bool))
               ((((/\) :bool->bool->bool)
                 ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                  ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                   (s :A->bool))))
                ((((/\) :bool->bool->bool)
                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                    (u :A->bool)) (t :A->bool)))
                 ((EVEN :num->bool)
                  ((CARD :(A->bool)->num) (t :A->bool))))))
              (t :A->bool))))))))
       ((((+) :num->num->num)
         ((CARD :((A->bool)->bool)->num)
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :((A->bool)->bool)->bool)
             (\(t :A->bool).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                 (v :A->bool))
                ((((/\) :bool->bool->bool)
                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                    (t :A->bool)) (s :A->bool)))
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (u :A->bool)) (t :A->bool)))
                  ((EVEN :num->bool)
                   ((CARD :(A->bool)->num) (t :A->bool))))))
               (t :A->bool))))))))
        ((CARD :((A->bool)->bool)->num)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :((A->bool)->bool)->bool)
            (\(t :A->bool).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                (v :A->bool))
               ((((/\) :bool->bool->bool)
                 ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                  (s :A->bool)))
                ((((/\) :bool->bool->bool)
                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                    (u :A->bool)) (t :A->bool)))
                 ((ODD :num->bool)
                  ((CARD :(A->bool)->num) (t :A->bool))))))
              (t :A->bool))))))))))))))) [1]
proof
  !(x:A) (s:A->bool).
      (u:A->bool) SUBSET (s:A->bool)
      ==> ~((x:A) IN (s:A->bool))
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (CARD:((A->bool)->bool)->num)
          {(t:A->bool) | (t:A->bool) SUBSET (x:A) INSERT (s:A->bool) /\
                         (u:A->bool) SUBSET (t:A->bool) /\
                         (ODD:num->bool)
                         ((CARD:(A->bool)->num) (t:A->bool))} =
          (CARD:((A->bool)->bool)->num)
          {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                         (u:A->bool) SUBSET (t:A->bool) /\
                         (ODD:num->bool)
                         ((CARD:(A->bool)->num) (t:A->bool))} +
          (CARD:((A->bool)->bool)->num)
          {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                         (u:A->bool) SUBSET (t:A->bool) /\
                         (EVEN:num->bool)
                         ((CARD:(A->bool)->num) (t:A->bool))} [2]
  proof
    let x be A;
    let s be A->bool;
    assume (u:A->bool) SUBSET (s:A->bool) [3];
    assume ~((x:A) IN (s:A->bool)) [4];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [5];
    ((((/\) :bool->bool->bool)
    (((!) :((A->bool)->bool)->bool)
    (\(x' :A->bool).
    (((!) :((A->bool)->bool)->bool)
     (\(y :A->bool).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((IN) :(A->bool)->((A->bool)->bool)->bool) (x' :A->bool))
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :((A->bool)->bool)->bool)
              (\(t :A->bool).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                  (v :A->bool))
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (t :A->bool)) (s :A->bool)))
                  ((((/\) :bool->bool->bool)
                    ((((SUBSET) :(A->bool)->(A->bool)->bool)
                      (u :A->bool)) (t :A->bool)))
                   ((EVEN :num->bool)
                    ((CARD :(A->bool)->num) (t :A->bool))))))
                (t :A->bool))))))))
         ((((/\) :bool->bool->bool)
           ((((IN) :(A->bool)->((A->bool)->bool)->bool) (y :A->bool))
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :((A->bool)->bool)->bool)
               (\(t :A->bool).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((/\) :bool->bool->bool)
                    ((((SUBSET) :(A->bool)->(A->bool)->bool)
                      (t :A->bool)) (s :A->bool)))
                   ((((/\) :bool->bool->bool)
                     ((((SUBSET) :(A->bool)->(A->bool)->bool)
                       (u :A->bool)) (t :A->bool)))
                    ((EVEN :num->bool)
                     ((CARD :(A->bool)->num) (t :A->bool))))))
                 (t :A->bool))))))))
          ((((=) :(A->bool)->(A->bool)->bool)
            ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (x' :A->bool)))
           ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (y :A->bool))))))
       ((((=) :(A->bool)->(A->bool)->bool) (x' :A->bool)) (y :A->bool))))))))
    ((((=) :num->num->bool)
    ((CARD :((A->bool)->bool)->num)
    ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
     (\(v :A->bool).
      (((?) :((A->bool)->bool)->bool)
       (\(t :A->bool).
        ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
          ((((/\) :bool->bool->bool)
            ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
             ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (s :A->bool))))
           ((((/\) :bool->bool->bool)
             ((((SUBSET) :(A->bool)->(A->bool)->bool) (u :A->bool))
              (t :A->bool)))
            ((ODD :num->bool) ((CARD :(A->bool)->num) (t :A->bool))))))
         (t :A->bool))))))))
    ((((+) :num->num->num)
    ((CARD :((A->bool)->bool)->num)
     ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
      (\(v :A->bool).
       (((?) :((A->bool)->bool)->bool)
        (\(t :A->bool).
         ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
           ((((/\) :bool->bool->bool)
             ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
              (s :A->bool)))
            ((((/\) :bool->bool->bool)
              ((((SUBSET) :(A->bool)->(A->bool)->bool) (u :A->bool))
               (t :A->bool)))
             ((ODD :num->bool) ((CARD :(A->bool)->num) (t :A->bool))))))
          (t :A->bool))))))))
    ((CARD :((A->bool)->bool)->num)
    (((IMAGE :((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
      (\(u :A->bool).
       ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (u :A->bool))))
     ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
      (\(v :A->bool).
       (((?) :((A->bool)->bool)->bool)
        (\(t :A->bool).
         ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
           ((((/\) :bool->bool->bool)
             ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
              (s :A->bool)))
            ((((/\) :bool->bool->bool)
              ((((SUBSET) :(A->bool)->(A->bool)->bool) (u :A->bool))
               (t :A->bool)))
             ((EVEN :num->bool) ((CARD :(A->bool)->num) (t :A->bool))))))
          (t :A->bool))))))))))) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (then_
  (then_
     (thenl_
        (then_
           (then_
              (then_
                 (then_
                    (then_
                       (then_
                          (then_
                             (then_
                                (then_
                                   (then_
                                      (then_
                                         (then_
                                            (then_
                                               (then_
                                                  (thenl_
                                                     (then_
                                                        (then_
                                                           (then_
                                                              (then_
                                                                 (thenl_
                                                                    CONJ_TAC
                                                                    [
                                                                    ASM
                                                                    SET_TAC
                                                                    [];
                                                                    ALL_TAC])
                                                                 (CONV_TAC
                                                                    SYM_CONV))
                                                              (MATCH_MP_TAC
                                                                 CARD_UNION_EQ))
                                                           (ASM_SIMP_TAC
                                                              [FINITE_SUBSETS_RESTRICT;
                                                              FINITE_INSERT]))
                                                        CONJ_TAC)
                                                     [then_
                                                        (then_
                                                           (REWRITE_TAC
                                                              [EXTENSION;
                                                              NOT_IN_EMPTY;
                                                              IN_INTER])
                                                           (REWRITE_TAC
                                                              [TAUT
                                                                 (parse_term
                                                                    "~(a /\\ b) <=> b ==> ~a");
                                                              FORALL_IN_IMAGE]))
                                                        (ASM SET_TAC []);
                                                     ALL_TAC])
                                                  (GEN_REWRITE_TAC I
                                                     [EXTENSION]))
                                               (X_GEN_TAC
                                                  (parse_term "t:A->bool")))
                                            (REWRITE_TAC
                                               [IN_ELIM_THM;
                                               IN_UNION;
                                               SUBSET_INSERT_EXISTS]))
                                         (REWRITE_TAC [IN_IMAGE; IN_ELIM_THM]))
                                      (REWRITE_TAC
                                         [RIGHT_OR_DISTRIB;
                                         LEFT_AND_EXISTS_THM])) AP_TERM_TAC)
                                AP_TERM_TAC) (GEN_REWRITE_TAC I [FUN_EQ_THM]))
                          (X_GEN_TAC (parse_term "v:A->bool")))
                       (ASM_CASES_TAC (parse_term "t = (x:A) INSERT v")))
                    (ASM_REWRITE_TAC []))
                 (ASM_CASES_TAC (parse_term "(v:A->bool) SUBSET s")))
              (ASM_REWRITE_TAC [])) BINOP_TAC) [ASM SET_TAC []; ALL_TAC])
     (ASM_MESON_TAC [CARD_CLAUSES; EVEN; NOT_ODD; FINITE_SUBSET; SUBSET]))
  (ASM_MESON_TAC [CARD_CLAUSES; EVEN; NOT_ODD; FINITE_SUBSET; SUBSET])),5,4,3;
    ((((/\) :bool->bool->bool)
      ((FINITE :((A->bool)->bool)->bool)
       ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
        (\(v :A->bool).
         (((?) :((A->bool)->bool)->bool)
          (\(t :A->bool).
           ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
             ((((/\) :bool->bool->bool)
               ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                (s :A->bool)))
              ((((/\) :bool->bool->bool)
                ((((SUBSET) :(A->bool)->(A->bool)->bool) (u :A->bool))
                 (t :A->bool)))
               ((EVEN :num->bool)
                ((CARD :(A->bool)->num) (t :A->bool)))))) (t :A->bool))))))))
     ((((/\) :bool->bool->bool)
       (((!) :((A->bool)->bool)->bool)
        (\(x' :A->bool).
         (((!) :((A->bool)->bool)->bool)
          (\(y :A->bool).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                 (x' :A->bool))
                ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                 (\(v :A->bool).
                  (((?) :((A->bool)->bool)->bool)
                   (\(t :A->bool).
                    ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                       (v :A->bool))
                      ((((/\) :bool->bool->bool)
                        ((((SUBSET) :(A->bool)->(A->bool)->bool)
                          (t :A->bool)) (s :A->bool)))
                       ((((/\) :bool->bool->bool)
                         ((((SUBSET) :(A->bool)->(A->bool)->bool)
                           (u :A->bool)) (t :A->bool)))
                        ((EVEN :num->bool)
                         ((CARD :(A->bool)->num) (t :A->bool))))))
                     (t :A->bool))))))))
              ((((/\) :bool->bool->bool)
                ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                  (y :A->bool))
                 ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                  (\(v :A->bool).
                   (((?) :((A->bool)->bool)->bool)
                    (\(t :A->bool).
                     ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                        (v :A->bool))
                       ((((/\) :bool->bool->bool)
                         ((((SUBSET) :(A->bool)->(A->bool)->bool)
                           (t :A->bool)) (s :A->bool)))
                        ((((/\) :bool->bool->bool)
                          ((((SUBSET) :(A->bool)->(A->bool)->bool)
                            (u :A->bool)) (t :A->bool)))
                         ((EVEN :num->bool)
                          ((CARD :(A->bool)->num) (t :A->bool))))))
                      (t :A->bool))))))))
               ((((=) :(A->bool)->(A->bool)->bool)
                 ((\(u :A->bool).
                   ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                    (u :A->bool))) (x' :A->bool)))
                ((\(u :A->bool).
                  ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                   (u :A->bool))) (y :A->bool))))))
            ((((=) :(A->bool)->(A->bool)->bool) (x' :A->bool))
             (y :A->bool))))))))
      ((((=) :num->num->bool)
        ((CARD :((A->bool)->bool)->num)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :((A->bool)->bool)->bool)
            (\(t :A->bool).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                (v :A->bool))
               ((((/\) :bool->bool->bool)
                 ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                  ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                   (s :A->bool))))
                ((((/\) :bool->bool->bool)
                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                    (u :A->bool)) (t :A->bool)))
                 ((ODD :num->bool)
                  ((CARD :(A->bool)->num) (t :A->bool))))))
              (t :A->bool))))))))
       ((((+) :num->num->num)
         ((CARD :((A->bool)->bool)->num)
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :((A->bool)->bool)->bool)
             (\(t :A->bool).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                 (v :A->bool))
                ((((/\) :bool->bool->bool)
                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                    (t :A->bool)) (s :A->bool)))
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (u :A->bool)) (t :A->bool)))
                  ((ODD :num->bool)
                   ((CARD :(A->bool)->num) (t :A->bool))))))
               (t :A->bool))))))))
        ((CARD :((A->bool)->bool)->num)
         (((IMAGE :((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
           (\(u :A->bool).
            ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (u :A->bool))))
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :((A->bool)->bool)->bool)
             (\(t :A->bool).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                 (v :A->bool))
                ((((/\) :bool->bool->bool)
                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                    (t :A->bool)) (s :A->bool)))
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (u :A->bool)) (t :A->bool)))
                  ((EVEN :num->bool)
                   ((CARD :(A->bool)->num) (t :A->bool))))))
               (t :A->bool)))))))))))) [7]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_SUBSETS_RESTRICT])),5,4,3,6;
    (((?) :(((A->bool)->A->bool)->bool)->bool)
     (\(f :(A->bool)->A->bool).
      ((((/\) :bool->bool->bool)
        ((FINITE :((A->bool)->bool)->bool)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :((A->bool)->bool)->bool)
            (\(t :A->bool).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                (v :A->bool))
               ((((/\) :bool->bool->bool)
                 ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                  (s :A->bool)))
                ((((/\) :bool->bool->bool)
                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                    (u :A->bool)) (t :A->bool)))
                 ((EVEN :num->bool)
                  ((CARD :(A->bool)->num) (t :A->bool))))))
              (t :A->bool))))))))
       ((((/\) :bool->bool->bool)
         (((!) :((A->bool)->bool)->bool)
          (\(x :A->bool).
           (((!) :((A->bool)->bool)->bool)
            (\(y :A->bool).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                   (x :A->bool))
                  ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                   (\(v :A->bool).
                    (((?) :((A->bool)->bool)->bool)
                     (\(t :A->bool).
                      ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                         (v :A->bool))
                        ((((/\) :bool->bool->bool)
                          ((((SUBSET) :(A->bool)->(A->bool)->bool)
                            (t :A->bool)) (s :A->bool)))
                         ((((/\) :bool->bool->bool)
                           ((((SUBSET) :(A->bool)->(A->bool)->bool)
                             (u :A->bool)) (t :A->bool)))
                          ((EVEN :num->bool)
                           ((CARD :(A->bool)->num) (t :A->bool))))))
                       (t :A->bool))))))))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                    (y :A->bool))
                   ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                    (\(v :A->bool).
                     (((?) :((A->bool)->bool)->bool)
                      (\(t :A->bool).
                       ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                          (v :A->bool))
                         ((((/\) :bool->bool->bool)
                           ((((SUBSET) :(A->bool)->(A->bool)->bool)
                             (t :A->bool)) (s :A->bool)))
                          ((((/\) :bool->bool->bool)
                            ((((SUBSET) :(A->bool)->(A->bool)->bool)
                              (u :A->bool)) (t :A->bool)))
                           ((EVEN :num->bool)
                            ((CARD :(A->bool)->num) (t :A->bool))))))
                        (t :A->bool))))))))
                 ((((=) :(A->bool)->(A->bool)->bool)
                   ((f :(A->bool)->A->bool) (x :A->bool)))
                  ((f :(A->bool)->A->bool) (y :A->bool))))))
              ((((=) :(A->bool)->(A->bool)->bool) (x :A->bool))
               (y :A->bool))))))))
        ((((=) :num->num->bool)
          ((CARD :((A->bool)->bool)->num)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :((A->bool)->bool)->bool)
              (\(t :A->bool).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                  (v :A->bool))
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (t :A->bool))
                    ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                     (s :A->bool))))
                  ((((/\) :bool->bool->bool)
                    ((((SUBSET) :(A->bool)->(A->bool)->bool)
                      (u :A->bool)) (t :A->bool)))
                   ((ODD :num->bool)
                    ((CARD :(A->bool)->num) (t :A->bool))))))
                (t :A->bool))))))))
         ((((+) :num->num->num)
           ((CARD :((A->bool)->bool)->num)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :((A->bool)->bool)->bool)
               (\(t :A->bool).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((/\) :bool->bool->bool)
                    ((((SUBSET) :(A->bool)->(A->bool)->bool)
                      (t :A->bool)) (s :A->bool)))
                   ((((/\) :bool->bool->bool)
                     ((((SUBSET) :(A->bool)->(A->bool)->bool)
                       (u :A->bool)) (t :A->bool)))
                    ((ODD :num->bool)
                     ((CARD :(A->bool)->num) (t :A->bool))))))
                 (t :A->bool))))))))
          ((CARD :((A->bool)->bool)->num)
           (((IMAGE :((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
             (f :(A->bool)->A->bool))
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :((A->bool)->bool)->bool)
               (\(t :A->bool).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((/\) :bool->bool->bool)
                    ((((SUBSET) :(A->bool)->(A->bool)->bool)
                      (t :A->bool)) (s :A->bool)))
                   ((((/\) :bool->bool->bool)
                     ((((SUBSET) :(A->bool)->(A->bool)->bool)
                       (u :A->bool)) (t :A->bool)))
                    ((EVEN :num->bool)
                     ((CARD :(A->bool)->num) (t :A->bool))))))
                 (t :A->bool)))))))))))))) [8]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "\\u. (x:A) INSERT u")),5,4,3,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (INST_TYPE [((parse_type "A"), (parse_type "B"))] CARD_ADJUST_LEMMA)),5,4,3,8;
  !(x:A) (s:A->bool).
      (u:A->bool) SUBSET (s:A->bool)
      ==> ~((x:A) IN (s:A->bool))
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (CARD:((A->bool)->bool)->num)
          {(t:A->bool) | (t:A->bool) SUBSET (x:A) INSERT (s:A->bool) /\
                         (u:A->bool) SUBSET (t:A->bool) /\
                         (EVEN:num->bool)
                         ((CARD:(A->bool)->num) (t:A->bool))} =
          (CARD:((A->bool)->bool)->num)
          {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                         (u:A->bool) SUBSET (t:A->bool) /\
                         (EVEN:num->bool)
                         ((CARD:(A->bool)->num) (t:A->bool))} +
          (CARD:((A->bool)->bool)->num)
          {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                         (u:A->bool) SUBSET (t:A->bool) /\
                         (ODD:num->bool)
                         ((CARD:(A->bool)->num) (t:A->bool))} [9]
  proof
    let x be A;
    let s be A->bool;
    assume (u:A->bool) SUBSET (s:A->bool) [10];
    assume ~((x:A) IN (s:A->bool)) [11];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [12];
    ((((/\) :bool->bool->bool)
      (((!) :((A->bool)->bool)->bool)
       (\(x' :A->bool).
        (((!) :((A->bool)->bool)->bool)
         (\(y :A->bool).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                (x' :A->bool))
               ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                (\(v :A->bool).
                 (((?) :((A->bool)->bool)->bool)
                  (\(t :A->bool).
                   ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                      (v :A->bool))
                     ((((/\) :bool->bool->bool)
                       ((((SUBSET) :(A->bool)->(A->bool)->bool)
                         (t :A->bool)) (s :A->bool)))
                      ((((/\) :bool->bool->bool)
                        ((((SUBSET) :(A->bool)->(A->bool)->bool)
                          (u :A->bool)) (t :A->bool)))
                       ((ODD :num->bool)
                        ((CARD :(A->bool)->num) (t :A->bool))))))
                    (t :A->bool))))))))
             ((((/\) :bool->bool->bool)
               ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                 (y :A->bool))
                ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                 (\(v :A->bool).
                  (((?) :((A->bool)->bool)->bool)
                   (\(t :A->bool).
                    ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                       (v :A->bool))
                      ((((/\) :bool->bool->bool)
                        ((((SUBSET) :(A->bool)->(A->bool)->bool)
                          (t :A->bool)) (s :A->bool)))
                       ((((/\) :bool->bool->bool)
                         ((((SUBSET) :(A->bool)->(A->bool)->bool)
                           (u :A->bool)) (t :A->bool)))
                        ((ODD :num->bool)
                         ((CARD :(A->bool)->num) (t :A->bool))))))
                     (t :A->bool))))))))
              ((((=) :(A->bool)->(A->bool)->bool)
                ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                 (x' :A->bool)))
               ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                (y :A->bool))))))
           ((((=) :(A->bool)->(A->bool)->bool) (x' :A->bool))
            (y :A->bool))))))))
     ((((=) :num->num->bool)
       ((CARD :((A->bool)->bool)->num)
        ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
         (\(v :A->bool).
          (((?) :((A->bool)->bool)->bool)
           (\(t :A->bool).
            ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
               (v :A->bool))
              ((((/\) :bool->bool->bool)
                ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                 ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                  (s :A->bool))))
               ((((/\) :bool->bool->bool)
                 ((((SUBSET) :(A->bool)->(A->bool)->bool) (u :A->bool))
                  (t :A->bool)))
                ((EVEN :num->bool)
                 ((CARD :(A->bool)->num) (t :A->bool))))))
             (t :A->bool))))))))
      ((((+) :num->num->num)
        ((CARD :((A->bool)->bool)->num)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :((A->bool)->bool)->bool)
            (\(t :A->bool).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                (v :A->bool))
               ((((/\) :bool->bool->bool)
                 ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                  (s :A->bool)))
                ((((/\) :bool->bool->bool)
                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                    (u :A->bool)) (t :A->bool)))
                 ((EVEN :num->bool)
                  ((CARD :(A->bool)->num) (t :A->bool))))))
              (t :A->bool))))))))
       ((CARD :((A->bool)->bool)->num)
        (((IMAGE :((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
          (\(u :A->bool).
           ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (u :A->bool))))
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :((A->bool)->bool)->bool)
            (\(t :A->bool).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                (v :A->bool))
               ((((/\) :bool->bool->bool)
                 ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                  (s :A->bool)))
                ((((/\) :bool->bool->bool)
                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                    (u :A->bool)) (t :A->bool)))
                 ((ODD :num->bool)
                  ((CARD :(A->bool)->num) (t :A->bool))))))
              (t :A->bool))))))))))) [13]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (then_
  (then_
     (thenl_
        (then_
           (then_
              (then_
                 (then_
                    (then_
                       (then_
                          (then_
                             (then_
                                (then_
                                   (then_
                                      (then_
                                         (then_
                                            (then_
                                               (then_
                                                  (thenl_
                                                     (then_
                                                        (then_
                                                           (then_
                                                              (then_
                                                                 (thenl_
                                                                    CONJ_TAC
                                                                    [
                                                                    ASM
                                                                    SET_TAC
                                                                    [];
                                                                    ALL_TAC])
                                                                 (CONV_TAC
                                                                    SYM_CONV))
                                                              (MATCH_MP_TAC
                                                                 CARD_UNION_EQ))
                                                           (ASM_SIMP_TAC
                                                              [FINITE_SUBSETS_RESTRICT;
                                                              FINITE_INSERT]))
                                                        CONJ_TAC)
                                                     [then_
                                                        (then_
                                                           (REWRITE_TAC
                                                              [EXTENSION;
                                                              NOT_IN_EMPTY;
                                                              IN_INTER])
                                                           (REWRITE_TAC
                                                              [TAUT
                                                                 (parse_term
                                                                    "~(a /\\ b) <=> b ==> ~a");
                                                              FORALL_IN_IMAGE]))
                                                        (ASM SET_TAC []);
                                                     ALL_TAC])
                                                  (GEN_REWRITE_TAC I
                                                     [EXTENSION]))
                                               (X_GEN_TAC
                                                  (parse_term "t:A->bool")))
                                            (REWRITE_TAC
                                               [IN_ELIM_THM;
                                               IN_UNION;
                                               SUBSET_INSERT_EXISTS]))
                                         (REWRITE_TAC [IN_IMAGE; IN_ELIM_THM]))
                                      (REWRITE_TAC
                                         [RIGHT_OR_DISTRIB;
                                         LEFT_AND_EXISTS_THM])) AP_TERM_TAC)
                                AP_TERM_TAC) (GEN_REWRITE_TAC I [FUN_EQ_THM]))
                          (X_GEN_TAC (parse_term "v:A->bool")))
                       (ASM_CASES_TAC (parse_term "t = (x:A) INSERT v")))
                    (ASM_REWRITE_TAC []))
                 (ASM_CASES_TAC (parse_term "(v:A->bool) SUBSET s")))
              (ASM_REWRITE_TAC [])) BINOP_TAC) [ASM SET_TAC []; ALL_TAC])
     (ASM_MESON_TAC [CARD_CLAUSES; EVEN; NOT_ODD; FINITE_SUBSET; SUBSET]))
  (ASM_MESON_TAC [CARD_CLAUSES; EVEN; NOT_ODD; FINITE_SUBSET; SUBSET])),12,11,10;
    ((((/\) :bool->bool->bool)
      ((FINITE :((A->bool)->bool)->bool)
       ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
        (\(v :A->bool).
         (((?) :((A->bool)->bool)->bool)
          (\(t :A->bool).
           ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
             ((((/\) :bool->bool->bool)
               ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                (s :A->bool)))
              ((((/\) :bool->bool->bool)
                ((((SUBSET) :(A->bool)->(A->bool)->bool) (u :A->bool))
                 (t :A->bool)))
               ((ODD :num->bool) ((CARD :(A->bool)->num) (t :A->bool))))))
            (t :A->bool))))))))
     ((((/\) :bool->bool->bool)
       (((!) :((A->bool)->bool)->bool)
        (\(x' :A->bool).
         (((!) :((A->bool)->bool)->bool)
          (\(y :A->bool).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                 (x' :A->bool))
                ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                 (\(v :A->bool).
                  (((?) :((A->bool)->bool)->bool)
                   (\(t :A->bool).
                    ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                       (v :A->bool))
                      ((((/\) :bool->bool->bool)
                        ((((SUBSET) :(A->bool)->(A->bool)->bool)
                          (t :A->bool)) (s :A->bool)))
                       ((((/\) :bool->bool->bool)
                         ((((SUBSET) :(A->bool)->(A->bool)->bool)
                           (u :A->bool)) (t :A->bool)))
                        ((ODD :num->bool)
                         ((CARD :(A->bool)->num) (t :A->bool))))))
                     (t :A->bool))))))))
              ((((/\) :bool->bool->bool)
                ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                  (y :A->bool))
                 ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                  (\(v :A->bool).
                   (((?) :((A->bool)->bool)->bool)
                    (\(t :A->bool).
                     ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                        (v :A->bool))
                       ((((/\) :bool->bool->bool)
                         ((((SUBSET) :(A->bool)->(A->bool)->bool)
                           (t :A->bool)) (s :A->bool)))
                        ((((/\) :bool->bool->bool)
                          ((((SUBSET) :(A->bool)->(A->bool)->bool)
                            (u :A->bool)) (t :A->bool)))
                         ((ODD :num->bool)
                          ((CARD :(A->bool)->num) (t :A->bool))))))
                      (t :A->bool))))))))
               ((((=) :(A->bool)->(A->bool)->bool)
                 ((\(u :A->bool).
                   ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                    (u :A->bool))) (x' :A->bool)))
                ((\(u :A->bool).
                  ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                   (u :A->bool))) (y :A->bool))))))
            ((((=) :(A->bool)->(A->bool)->bool) (x' :A->bool))
             (y :A->bool))))))))
      ((((=) :num->num->bool)
        ((CARD :((A->bool)->bool)->num)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :((A->bool)->bool)->bool)
            (\(t :A->bool).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                (v :A->bool))
               ((((/\) :bool->bool->bool)
                 ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                  ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                   (s :A->bool))))
                ((((/\) :bool->bool->bool)
                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                    (u :A->bool)) (t :A->bool)))
                 ((EVEN :num->bool)
                  ((CARD :(A->bool)->num) (t :A->bool))))))
              (t :A->bool))))))))
       ((((+) :num->num->num)
         ((CARD :((A->bool)->bool)->num)
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :((A->bool)->bool)->bool)
             (\(t :A->bool).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                 (v :A->bool))
                ((((/\) :bool->bool->bool)
                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                    (t :A->bool)) (s :A->bool)))
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (u :A->bool)) (t :A->bool)))
                  ((EVEN :num->bool)
                   ((CARD :(A->bool)->num) (t :A->bool))))))
               (t :A->bool))))))))
        ((CARD :((A->bool)->bool)->num)
         (((IMAGE :((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
           (\(u :A->bool).
            ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (u :A->bool))))
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :((A->bool)->bool)->bool)
             (\(t :A->bool).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                 (v :A->bool))
                ((((/\) :bool->bool->bool)
                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                    (t :A->bool)) (s :A->bool)))
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (u :A->bool)) (t :A->bool)))
                  ((ODD :num->bool)
                   ((CARD :(A->bool)->num) (t :A->bool))))))
               (t :A->bool)))))))))))) [14]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_SUBSETS_RESTRICT])),12,11,10,13;
    (((?) :(((A->bool)->A->bool)->bool)->bool)
     (\(f :(A->bool)->A->bool).
      ((((/\) :bool->bool->bool)
        ((FINITE :((A->bool)->bool)->bool)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :((A->bool)->bool)->bool)
            (\(t :A->bool).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                (v :A->bool))
               ((((/\) :bool->bool->bool)
                 ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                  (s :A->bool)))
                ((((/\) :bool->bool->bool)
                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                    (u :A->bool)) (t :A->bool)))
                 ((ODD :num->bool)
                  ((CARD :(A->bool)->num) (t :A->bool))))))
              (t :A->bool))))))))
       ((((/\) :bool->bool->bool)
         (((!) :((A->bool)->bool)->bool)
          (\(x :A->bool).
           (((!) :((A->bool)->bool)->bool)
            (\(y :A->bool).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                   (x :A->bool))
                  ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                   (\(v :A->bool).
                    (((?) :((A->bool)->bool)->bool)
                     (\(t :A->bool).
                      ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                         (v :A->bool))
                        ((((/\) :bool->bool->bool)
                          ((((SUBSET) :(A->bool)->(A->bool)->bool)
                            (t :A->bool)) (s :A->bool)))
                         ((((/\) :bool->bool->bool)
                           ((((SUBSET) :(A->bool)->(A->bool)->bool)
                             (u :A->bool)) (t :A->bool)))
                          ((ODD :num->bool)
                           ((CARD :(A->bool)->num) (t :A->bool))))))
                       (t :A->bool))))))))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                    (y :A->bool))
                   ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                    (\(v :A->bool).
                     (((?) :((A->bool)->bool)->bool)
                      (\(t :A->bool).
                       ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                          (v :A->bool))
                         ((((/\) :bool->bool->bool)
                           ((((SUBSET) :(A->bool)->(A->bool)->bool)
                             (t :A->bool)) (s :A->bool)))
                          ((((/\) :bool->bool->bool)
                            ((((SUBSET) :(A->bool)->(A->bool)->bool)
                              (u :A->bool)) (t :A->bool)))
                           ((ODD :num->bool)
                            ((CARD :(A->bool)->num) (t :A->bool))))))
                        (t :A->bool))))))))
                 ((((=) :(A->bool)->(A->bool)->bool)
                   ((f :(A->bool)->A->bool) (x :A->bool)))
                  ((f :(A->bool)->A->bool) (y :A->bool))))))
              ((((=) :(A->bool)->(A->bool)->bool) (x :A->bool))
               (y :A->bool))))))))
        ((((=) :num->num->bool)
          ((CARD :((A->bool)->bool)->num)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :((A->bool)->bool)->bool)
              (\(t :A->bool).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                  (v :A->bool))
                 ((((/\) :bool->bool->bool)
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (t :A->bool))
                    ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                     (s :A->bool))))
                  ((((/\) :bool->bool->bool)
                    ((((SUBSET) :(A->bool)->(A->bool)->bool)
                      (u :A->bool)) (t :A->bool)))
                   ((EVEN :num->bool)
                    ((CARD :(A->bool)->num) (t :A->bool))))))
                (t :A->bool))))))))
         ((((+) :num->num->num)
           ((CARD :((A->bool)->bool)->num)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :((A->bool)->bool)->bool)
               (\(t :A->bool).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((/\) :bool->bool->bool)
                    ((((SUBSET) :(A->bool)->(A->bool)->bool)
                      (t :A->bool)) (s :A->bool)))
                   ((((/\) :bool->bool->bool)
                     ((((SUBSET) :(A->bool)->(A->bool)->bool)
                       (u :A->bool)) (t :A->bool)))
                    ((EVEN :num->bool)
                     ((CARD :(A->bool)->num) (t :A->bool))))))
                 (t :A->bool))))))))
          ((CARD :((A->bool)->bool)->num)
           (((IMAGE :((A->bool)->A->bool)->((A->bool)->bool)->(A->bool)->bool)
             (f :(A->bool)->A->bool))
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :((A->bool)->bool)->bool)
               (\(t :A->bool).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((/\) :bool->bool->bool)
                    ((((SUBSET) :(A->bool)->(A->bool)->bool)
                      (t :A->bool)) (s :A->bool)))
                   ((((/\) :bool->bool->bool)
                     ((((SUBSET) :(A->bool)->(A->bool)->bool)
                       (u :A->bool)) (t :A->bool)))
                    ((ODD :num->bool)
                     ((CARD :(A->bool)->num) (t :A->bool))))))
                 (t :A->bool)))))))))))))) [15]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "\\u. (x:A) INSERT u")),12,11,10,14;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (INST_TYPE [((parse_type "A"), (parse_type "B"))] CARD_ADJUST_LEMMA)),12,11,10,15;
qed by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,9;
|miz}));;

let CARD_SUBSUPERSETS_EVEN_ODD = Miz3_inline.prove
 (`!s u:A->bool.
        FINITE u /\ s PSUBSET u
        ==> CARD {t | s SUBSET t /\ t SUBSET u /\ EVEN(CARD t)} =
            CARD {t | s SUBSET t /\ t SUBSET u /\ ODD(CARD t)}`,
  ("@binding:100/inclusion_exclusion.ml:275:4:CARD_SUBSUPERSETS_EVEN_ODD:0", {miz|!(s:A->bool) (u:A->bool).
    (FINITE:(A->bool)->bool) (u:A->bool) /\
    (s:A->bool) PSUBSET (u:A->bool)
    ==> (CARD:((A->bool)->bool)->num)
        {(t:A->bool) | (s:A->bool) SUBSET (t:A->bool) /\
                       (t:A->bool) SUBSET (u:A->bool) /\
                       (EVEN:num->bool)
                       ((CARD:(A->bool)->num) (t:A->bool))} =
        (CARD:((A->bool)->bool)->num)
        {(t:A->bool) | (s:A->bool) SUBSET (t:A->bool) /\
                       (t:A->bool) SUBSET (u:A->bool) /\
                       (ODD:num->bool)
                       ((CARD:(A->bool)->num) (t:A->bool))} [1]
proof
  !(u:A->bool) (s:A->bool).
      (FINITE:(A->bool)->bool) (u:A->bool) /\
      (s:A->bool) PSUBSET (u:A->bool)
      ==> (CARD:((A->bool)->bool)->num)
          {(t:A->bool) | (t:A->bool) SUBSET (u:A->bool) /\
                         (s:A->bool) SUBSET (t:A->bool) /\
                         (EVEN:num->bool)
                         ((CARD:(A->bool)->num) (t:A->bool))} =
          (CARD:((A->bool)->bool)->num)
          {(t:A->bool) | (t:A->bool) SUBSET (u:A->bool) /\
                         (s:A->bool) SUBSET (t:A->bool) /\
                         (ODD:num->bool)
                         ((CARD:(A->bool)->num) (t:A->bool))} [2]
  proof
    let u s be A->bool;
    (!(u':A->bool).
         (CARD:(A->bool)->num) (u':A->bool) <
         (CARD:(A->bool)->num) (u:A->bool)
         ==> (FINITE:(A->bool)->bool) (u':A->bool) /\
             (s:A->bool) PSUBSET (u':A->bool)
         ==> (CARD:((A->bool)->bool)->num)
             {(t:A->bool) | (t:A->bool) SUBSET (u':A->bool) /\
                            (s:A->bool) SUBSET (t:A->bool) /\
                            (EVEN:num->bool)
                            ((CARD:(A->bool)->num) (t:A->bool))} =
             (CARD:((A->bool)->bool)->num)
             {(t:A->bool) | (t:A->bool) SUBSET (u':A->bool) /\
                            (s:A->bool) SUBSET (t:A->bool) /\
                            (ODD:num->bool)
                            ((CARD:(A->bool)->num) (t:A->bool))})
    ==> (FINITE:(A->bool)->bool) (u:A->bool) /\
        (s:A->bool) PSUBSET (u:A->bool)
    ==> (CARD:((A->bool)->bool)->num)
        {(t:A->bool) | (t:A->bool) SUBSET (u:A->bool) /\
                       (s:A->bool) SUBSET (t:A->bool) /\
                       (EVEN:num->bool)
                       ((CARD:(A->bool)->num) (t:A->bool))} =
        (CARD:((A->bool)->bool)->num)
        {(t:A->bool) | (t:A->bool) SUBSET (u:A->bool) /\
                       (s:A->bool) SUBSET (t:A->bool) /\
                       (ODD:num->bool)
                       ((CARD:(A->bool)->num) (t:A->bool))} [3]
    proof
      assume !(u':A->bool).
                 (CARD:(A->bool)->num) (u':A->bool) <
                 (CARD:(A->bool)->num) (u:A->bool)
                 ==> (FINITE:(A->bool)->bool) (u':A->bool) /\
                     (s:A->bool) PSUBSET (u':A->bool)
                 ==> (CARD:((A->bool)->bool)->num)
                     {(t:A->bool) | (t:A->bool) SUBSET (u':A->bool) /\
                                    (s:A->bool) SUBSET (t:A->bool) /\
                                    (EVEN:num->bool)
                                    ((CARD:(A->bool)->num) (t:A->bool))} =
                     (CARD:((A->bool)->bool)->num)
                     {(t:A->bool) | (t:A->bool) SUBSET (u':A->bool) /\
                                    (s:A->bool) SUBSET (t:A->bool) /\
                                    (ODD:num->bool)
                                    ((CARD:(A->bool)->num) (t:A->bool))} [4];
      (s:A->bool) SUBSET (u:A->bool)
      ==> (FINITE:(A->bool)->bool) (u:A->bool)
      ==> (?(a:A). (a:A) IN (u:A->bool) /\ ~((a:A) IN (s:A->bool)))
      ==> (CARD:((A->bool)->bool)->num)
          {(t:A->bool) | (t:A->bool) SUBSET (u:A->bool) /\
                         (s:A->bool) SUBSET (t:A->bool) /\
                         (EVEN:num->bool)
                         ((CARD:(A->bool)->num) (t:A->bool))} =
          (CARD:((A->bool)->bool)->num)
          {(t:A->bool) | (t:A->bool) SUBSET (u:A->bool) /\
                         (s:A->bool) SUBSET (t:A->bool) /\
                         (ODD:num->bool)
                         ((CARD:(A->bool)->num) (t:A->bool))} [5]
      proof
        assume (s:A->bool) SUBSET (u:A->bool) [6];
        assume (FINITE:(A->bool)->bool) (u:A->bool) [7];
        !(x:A).
            ~((x:A) IN (s:A->bool))
            ==> (x:A) IN (u:A->bool)
            ==> (CARD:((A->bool)->bool)->num)
                {(t:A->bool) | (t:A->bool) SUBSET (u:A->bool) /\
                               (s:A->bool) SUBSET (t:A->bool) /\
                               (EVEN:num->bool)
                               ((CARD:(A->bool)->num) (t:A->bool))} =
                (CARD:((A->bool)->bool)->num)
                {(t:A->bool) | (t:A->bool) SUBSET (u:A->bool) /\
                               (s:A->bool) SUBSET (t:A->bool) /\
                               (ODD:num->bool)
                               ((CARD:(A->bool)->num) (t:A->bool))} [8]
        proof
          let x be A;
          assume ~((x:A) IN (s:A->bool)) [9];
          assume (x:A) IN (u:A->bool) [10];
          ~((x:A) IN (s:A->bool))
          ==> (s:A->bool) SUBSET
              (x:A) INSERT ((u:A->bool) DELETE (x:A))
          ==> (FINITE:(A->bool)->bool)
              ((x:A) INSERT ((u:A->bool) DELETE (x:A)))
          ==> (!(u':A->bool).
                   (CARD:(A->bool)->num) (u':A->bool) <
                   (CARD:(A->bool)->num)
                   ((x:A) INSERT ((u:A->bool) DELETE (x:A)))
                   ==> (FINITE:(A->bool)->bool) (u':A->bool) /\
                       (s:A->bool) PSUBSET (u':A->bool)
                   ==> (CARD:((A->bool)->bool)->num)
                       {(t:A->bool) | (t:A->bool) SUBSET (u':A->bool) /\
                                      (s:A->bool) SUBSET (t:A->bool) /\
                                      (EVEN:num->bool)
                                      ((CARD:(A->bool)->num)
                                      (t:A->bool))} =
                       (CARD:((A->bool)->bool)->num)
                       {(t:A->bool) | (t:A->bool) SUBSET (u':A->bool) /\
                                      (s:A->bool) SUBSET (t:A->bool) /\
                                      (ODD:num->bool)
                                      ((CARD:(A->bool)->num)
                                      (t:A->bool))})
          ==> (CARD:((A->bool)->bool)->num)
              {(t:A->bool) | (t:A->bool) SUBSET
                             (x:A) INSERT ((u:A->bool) DELETE (x:A)) /\
                             (s:A->bool) SUBSET (t:A->bool) /\
                             (EVEN:num->bool)
                             ((CARD:(A->bool)->num) (t:A->bool))} =
              (CARD:((A->bool)->bool)->num)
              {(t:A->bool) | (t:A->bool) SUBSET
                             (x:A) INSERT ((u:A->bool) DELETE (x:A)) /\
                             (s:A->bool) SUBSET (t:A->bool) /\
                             (ODD:num->bool)
                             ((CARD:(A->bool)->num) (t:A->bool))} [11]
          proof
            assume ~((x:A) IN (s:A->bool)) [12];
            assume (s:A->bool) SUBSET
                   (x:A) INSERT ((u:A->bool) DELETE (x:A)) [13];
            assume (FINITE:(A->bool)->bool)
                   ((x:A) INSERT ((u:A->bool) DELETE (x:A))) [14];
            assume !(u':A->bool).
                       (CARD:(A->bool)->num) (u':A->bool) <
                       (CARD:(A->bool)->num)
                       ((x:A) INSERT ((u:A->bool) DELETE (x:A)))
                       ==> (FINITE:(A->bool)->bool) (u':A->bool) /\
                           (s:A->bool) PSUBSET (u':A->bool)
                       ==> (CARD:((A->bool)->bool)->num)
                           {(t:A->bool) | (t:A->bool) SUBSET
                                          (u':A->bool) /\
                                          (s:A->bool) SUBSET
                                          (t:A->bool) /\
                                          (EVEN:num->bool)
                                          ((CARD:(A->bool)->num)
                                          (t:A->bool))} =
                           (CARD:((A->bool)->bool)->num)
                           {(t:A->bool) | (t:A->bool) SUBSET
                                          (u':A->bool) /\
                                          (s:A->bool) SUBSET
                                          (t:A->bool) /\
                                          (ODD:num->bool)
                                          ((CARD:(A->bool)->num)
                                          (t:A->bool))} [15];
            !(v:A->bool).
                (u:A->bool) DELETE (x:A) = (v:A->bool)
                ==> ~((x:A) IN (s:A->bool))
                ==> (s:A->bool) SUBSET (x:A) INSERT (v:A->bool)
                ==> (FINITE:(A->bool)->bool) ((x:A) INSERT (v:A->bool))
                ==> (!(u':A->bool).
                         (CARD:(A->bool)->num) (u':A->bool) <
                         (CARD:(A->bool)->num)
                         ((x:A) INSERT (v:A->bool))
                         ==> (FINITE:(A->bool)->bool) (u':A->bool) /\
                             (s:A->bool) PSUBSET (u':A->bool)
                         ==> (CARD:((A->bool)->bool)->num)
                             {(t:A->bool) | (t:A->bool) SUBSET
                                            (u':A->bool) /\
                                            (s:A->bool) SUBSET
                                            (t:A->bool) /\
                                            (EVEN:num->bool)
                                            ((CARD:(A->bool)->num)
                                            (t:A->bool))} =
                             (CARD:((A->bool)->bool)->num)
                             {(t:A->bool) | (t:A->bool) SUBSET
                                            (u':A->bool) /\
                                            (s:A->bool) SUBSET
                                            (t:A->bool) /\
                                            (ODD:num->bool)
                                            ((CARD:(A->bool)->num)
                                            (t:A->bool))})
                ==> ~((x:A) IN (v:A->bool))
                ==> (CARD:((A->bool)->bool)->num)
                    {(t:A->bool) | (t:A->bool) SUBSET
                                   (x:A) INSERT (v:A->bool) /\
                                   (s:A->bool) SUBSET (t:A->bool) /\
                                   (EVEN:num->bool)
                                   ((CARD:(A->bool)->num) (t:A->bool))} =
                    (CARD:((A->bool)->bool)->num)
                    {(t:A->bool) | (t:A->bool) SUBSET
                                   (x:A) INSERT (v:A->bool) /\
                                   (s:A->bool) SUBSET (t:A->bool) /\
                                   (ODD:num->bool)
                                   ((CARD:(A->bool)->num) (t:A->bool))} [16]
            proof
              let v be A->bool;
              assume (u:A->bool) DELETE (x:A) = (v:A->bool) [17];
              assume ~((x:A) IN (s:A->bool)) [18];
              assume (s:A->bool) SUBSET (x:A) INSERT (v:A->bool) [19];
              assume (FINITE:(A->bool)->bool)
                     ((x:A) INSERT (v:A->bool)) [20];
              assume !(u':A->bool).
                         (CARD:(A->bool)->num) (u':A->bool) <
                         (CARD:(A->bool)->num)
                         ((x:A) INSERT (v:A->bool))
                         ==> (FINITE:(A->bool)->bool) (u':A->bool) /\
                             (s:A->bool) PSUBSET (u':A->bool)
                         ==> (CARD:((A->bool)->bool)->num)
                             {(t:A->bool) | (t:A->bool) SUBSET
                                            (u':A->bool) /\
                                            (s:A->bool) SUBSET
                                            (t:A->bool) /\
                                            (EVEN:num->bool)
                                            ((CARD:(A->bool)->num)
                                            (t:A->bool))} =
                             (CARD:((A->bool)->bool)->num)
                             {(t:A->bool) | (t:A->bool) SUBSET
                                            (u':A->bool) /\
                                            (s:A->bool) SUBSET
                                            (t:A->bool) /\
                                            (ODD:num->bool)
                                            ((CARD:(A->bool)->num)
                                            (t:A->bool))} [21];
              ~((x:A) IN (v:A->bool))
              ==> (CARD:((A->bool)->bool)->num)
                  {(t:A->bool) | (t:A->bool) SUBSET
                                 (x:A) INSERT (v:A->bool) /\
                                 (s:A->bool) SUBSET (t:A->bool) /\
                                 (EVEN:num->bool)
                                 ((CARD:(A->bool)->num) (t:A->bool))} =
                  (CARD:((A->bool)->bool)->num)
                  {(t:A->bool) | (t:A->bool) SUBSET
                                 (x:A) INSERT (v:A->bool) /\
                                 (s:A->bool) SUBSET (t:A->bool) /\
                                 (ODD:num->bool)
                                 ((CARD:(A->bool)->num) (t:A->bool))} [22]
              proof
                assume ~((x:A) IN (v:A->bool)) [23];
                (FINITE:(A->bool)->bool) (v:A->bool) /\
                (s:A->bool) SUBSET (v:A->bool) [24]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM SET_TAC [FINITE_INSERT]),21,20,19,18,17,23;
                (s:A->bool) SUBSET (v:A->bool)
                ==> (FINITE:(A->bool)->bool) (v:A->bool)
                ==> (CARD:((A->bool)->bool)->num)
                    {(t:A->bool) | (t:A->bool) SUBSET
                                   (x:A) INSERT (v:A->bool) /\
                                   (s:A->bool) SUBSET (t:A->bool) /\
                                   (EVEN:num->bool)
                                   ((CARD:(A->bool)->num) (t:A->bool))} =
                    (CARD:((A->bool)->bool)->num)
                    {(t:A->bool) | (t:A->bool) SUBSET
                                   (x:A) INSERT (v:A->bool) /\
                                   (s:A->bool) SUBSET (t:A->bool) /\
                                   (ODD:num->bool)
                                   ((CARD:(A->bool)->num) (t:A->bool))} [25]
                proof
                  assume (s:A->bool) SUBSET (v:A->bool) [26];
                  assume (FINITE:(A->bool)->bool) (v:A->bool) [27];
                  ((((==>) :bool->bool->bool)
                    ((((=) :(A->bool)->(A->bool)->bool) (s :A->bool))
                     (v :A->bool)))
                   ((((=) :num->num->bool)
                     ((((+) :num->num->num)
                       ((CARD :((A->bool)->bool)->num)
                        ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                         (\(v' :A->bool).
                          (((?) :((A->bool)->bool)->bool)
                           (\(t :A->bool).
                            ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                               (v' :A->bool))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                  (t :A->bool)) (v :A->bool)))
                               ((((/\) :bool->bool->bool)
                                 ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                   (s :A->bool)) (t :A->bool)))
                                ((EVEN :num->bool)
                                 ((CARD :(A->bool)->num) (t :A->bool))))))
                             (t :A->bool))))))))
                      ((CARD :((A->bool)->bool)->num)
                       ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                        (\(v' :A->bool).
                         (((?) :((A->bool)->bool)->bool)
                          (\(t :A->bool).
                           ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                              (v' :A->bool))
                             ((((/\) :bool->bool->bool)
                               ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                 (t :A->bool)) (v :A->bool)))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                  (s :A->bool)) (t :A->bool)))
                               ((ODD :num->bool)
                                ((CARD :(A->bool)->num) (t :A->bool))))))
                            (t :A->bool)))))))))
                    ((((+) :num->num->num)
                      ((CARD :((A->bool)->bool)->num)
                       ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                        (\(v' :A->bool).
                         (((?) :((A->bool)->bool)->bool)
                          (\(t :A->bool).
                           ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                              (v' :A->bool))
                             ((((/\) :bool->bool->bool)
                               ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                 (t :A->bool)) (v :A->bool)))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                  (s :A->bool)) (t :A->bool)))
                               ((ODD :num->bool)
                                ((CARD :(A->bool)->num) (t :A->bool))))))
                            (t :A->bool))))))))
                     ((CARD :((A->bool)->bool)->num)
                      ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                       (\(v' :A->bool).
                        (((?) :((A->bool)->bool)->bool)
                         (\(t :A->bool).
                          ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                             (v' :A->bool))
                            ((((/\) :bool->bool->bool)
                              ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                (t :A->bool)) (v :A->bool)))
                             ((((/\) :bool->bool->bool)
                               ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                 (s :A->bool)) (t :A->bool)))
                              ((EVEN :num->bool)
                               ((CARD :(A->bool)->num) (t :A->bool))))))
                           (t :A->bool)))))))))) [28]
                  proof
                    assume (s:A->bool) = (v:A->bool) [29];
                    ((((=) :num->num->bool)
                      ((((+) :num->num->num)
                        ((CARD :((A->bool)->bool)->num)
                         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                          (\(v' :A->bool).
                           (((?) :((A->bool)->bool)->bool)
                            (\(t :A->bool).
                             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                                (v' :A->bool))
                               ((((/\) :bool->bool->bool)
                                 ((((/\) :bool->bool->bool)
                                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                     (t :A->bool)) (v :A->bool)))
                                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                    (s :A->bool)) (t :A->bool))))
                                ((EVEN :num->bool)
                                 ((CARD :(A->bool)->num) (t :A->bool)))))
                              (t :A->bool))))))))
                       ((CARD :((A->bool)->bool)->num)
                        ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                         (\(v' :A->bool).
                          (((?) :((A->bool)->bool)->bool)
                           (\(t :A->bool).
                            ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                               (v' :A->bool))
                              ((((/\) :bool->bool->bool)
                                ((((/\) :bool->bool->bool)
                                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                    (t :A->bool)) (v :A->bool)))
                                 ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                   (s :A->bool)) (t :A->bool))))
                               ((ODD :num->bool)
                                ((CARD :(A->bool)->num) (t :A->bool)))))
                             (t :A->bool)))))))))
                     ((((+) :num->num->num)
                       ((CARD :((A->bool)->bool)->num)
                        ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                         (\(v' :A->bool).
                          (((?) :((A->bool)->bool)->bool)
                           (\(t :A->bool).
                            ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                               (v' :A->bool))
                              ((((/\) :bool->bool->bool)
                                ((((/\) :bool->bool->bool)
                                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                    (t :A->bool)) (v :A->bool)))
                                 ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                   (s :A->bool)) (t :A->bool))))
                               ((ODD :num->bool)
                                ((CARD :(A->bool)->num) (t :A->bool)))))
                             (t :A->bool))))))))
                      ((CARD :((A->bool)->bool)->num)
                       ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                        (\(v' :A->bool).
                         (((?) :((A->bool)->bool)->bool)
                          (\(t :A->bool).
                           ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                              (v' :A->bool))
                             ((((/\) :bool->bool->bool)
                               ((((/\) :bool->bool->bool)
                                 ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                   (t :A->bool)) (v :A->bool)))
                                ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                  (s :A->bool)) (t :A->bool))))
                              ((EVEN :num->bool)
                               ((CARD :(A->bool)->num) (t :A->bool)))))
                            (t :A->bool))))))))) [30]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (MATCH_ACCEPT_TAC ADD_SYM),21,20,19,18,17,23,27,26,29;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [CONJ_ASSOC; SUBSET_ANTISYM_EQ]),21,20,19,18,17,23,27,26,29,30;
                  ((((==>) :bool->bool->bool)
                    (((~) :bool->bool)
                     ((((=) :(A->bool)->(A->bool)->bool) (s :A->bool))
                      (v :A->bool))))
                   ((((=) :num->num->bool)
                     ((((+) :num->num->num)
                       ((CARD :((A->bool)->bool)->num)
                        ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                         (\(v' :A->bool).
                          (((?) :((A->bool)->bool)->bool)
                           (\(t :A->bool).
                            ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                               (v' :A->bool))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                  (t :A->bool)) (v :A->bool)))
                               ((((/\) :bool->bool->bool)
                                 ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                   (s :A->bool)) (t :A->bool)))
                                ((EVEN :num->bool)
                                 ((CARD :(A->bool)->num) (t :A->bool))))))
                             (t :A->bool))))))))
                      ((CARD :((A->bool)->bool)->num)
                       ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                        (\(v' :A->bool).
                         (((?) :((A->bool)->bool)->bool)
                          (\(t :A->bool).
                           ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                              (v' :A->bool))
                             ((((/\) :bool->bool->bool)
                               ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                 (t :A->bool)) (v :A->bool)))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                  (s :A->bool)) (t :A->bool)))
                               ((ODD :num->bool)
                                ((CARD :(A->bool)->num) (t :A->bool))))))
                            (t :A->bool)))))))))
                    ((((+) :num->num->num)
                      ((CARD :((A->bool)->bool)->num)
                       ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                        (\(v' :A->bool).
                         (((?) :((A->bool)->bool)->bool)
                          (\(t :A->bool).
                           ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                              (v' :A->bool))
                             ((((/\) :bool->bool->bool)
                               ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                 (t :A->bool)) (v :A->bool)))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                  (s :A->bool)) (t :A->bool)))
                               ((ODD :num->bool)
                                ((CARD :(A->bool)->num) (t :A->bool))))))
                            (t :A->bool))))))))
                     ((CARD :((A->bool)->bool)->num)
                      ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                       (\(v' :A->bool).
                        (((?) :((A->bool)->bool)->bool)
                         (\(t :A->bool).
                          ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                             (v' :A->bool))
                            ((((/\) :bool->bool->bool)
                              ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                (t :A->bool)) (v :A->bool)))
                             ((((/\) :bool->bool->bool)
                               ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                 (s :A->bool)) (t :A->bool)))
                              ((EVEN :num->bool)
                               ((CARD :(A->bool)->num) (t :A->bool))))))
                           (t :A->bool)))))))))) [31]
                  proof
                    assume ~((s:A->bool) = (v:A->bool)) [32];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [CARD_CLAUSES; LT; PSUBSET]),21,20,19,18,17,23,27,26,32;
                  ((((=) :num->num->bool)
                    ((((+) :num->num->num)
                      ((CARD :((A->bool)->bool)->num)
                       ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                        (\(v' :A->bool).
                         (((?) :((A->bool)->bool)->bool)
                          (\(t :A->bool).
                           ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                              (v' :A->bool))
                             ((((/\) :bool->bool->bool)
                               ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                 (t :A->bool)) (v :A->bool)))
                              ((((/\) :bool->bool->bool)
                                ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                  (s :A->bool)) (t :A->bool)))
                               ((EVEN :num->bool)
                                ((CARD :(A->bool)->num) (t :A->bool))))))
                            (t :A->bool))))))))
                     ((CARD :((A->bool)->bool)->num)
                      ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                       (\(v' :A->bool).
                        (((?) :((A->bool)->bool)->bool)
                         (\(t :A->bool).
                          ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                             (v' :A->bool))
                            ((((/\) :bool->bool->bool)
                              ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                (t :A->bool)) (v :A->bool)))
                             ((((/\) :bool->bool->bool)
                               ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                 (s :A->bool)) (t :A->bool)))
                              ((ODD :num->bool)
                               ((CARD :(A->bool)->num) (t :A->bool))))))
                           (t :A->bool)))))))))
                   ((((+) :num->num->num)
                     ((CARD :((A->bool)->bool)->num)
                      ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                       (\(v' :A->bool).
                        (((?) :((A->bool)->bool)->bool)
                         (\(t :A->bool).
                          ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                             (v' :A->bool))
                            ((((/\) :bool->bool->bool)
                              ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                (t :A->bool)) (v :A->bool)))
                             ((((/\) :bool->bool->bool)
                               ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                 (s :A->bool)) (t :A->bool)))
                              ((ODD :num->bool)
                               ((CARD :(A->bool)->num) (t :A->bool))))))
                           (t :A->bool))))))))
                    ((CARD :((A->bool)->bool)->num)
                     ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                      (\(v' :A->bool).
                       (((?) :((A->bool)->bool)->bool)
                        (\(t :A->bool).
                         ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                            (v' :A->bool))
                           ((((/\) :bool->bool->bool)
                             ((((SUBSET) :(A->bool)->(A->bool)->bool)
                               (t :A->bool)) (v :A->bool)))
                            ((((/\) :bool->bool->bool)
                              ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                (s :A->bool)) (t :A->bool)))
                             ((EVEN :num->bool)
                              ((CARD :(A->bool)->num) (t :A->bool))))))
                          (t :A->bool))))))))) [33]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "s:A->bool = v")),21,20,19,18,17,23,27,26,28,31;
                  (CARD:((A->bool)->bool)->num)
                  {(t:A->bool) | (t:A->bool) SUBSET
                                 (x:A) INSERT (v:A->bool) /\
                                 (s:A->bool) SUBSET (t:A->bool) /\
                                 (EVEN:num->bool)
                                 ((CARD:(A->bool)->num) (t:A->bool))} =
                  (CARD:((A->bool)->bool)->num)
                  {(t:A->bool) | (t:A->bool) SUBSET
                                 (x:A) INSERT (v:A->bool) /\
                                 (s:A->bool) SUBSET (t:A->bool) /\
                                 (ODD:num->bool)
                                 ((CARD:(A->bool)->num) (t:A->bool))} [34]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_SUBSETS_STEP]),21,20,19,18,17,23,27,26,33;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),21,20,19,18,17,23,27,26,34;
              qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "FINITE v /\\ (s:A->bool) SUBSET v")
  STRIP_ASSUME_TAC),21,20,19,18,17,23,24,25;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),21,20,19,18,17,22;
            ~((x:A) IN (u:A->bool) DELETE (x:A))
            ==> (CARD:((A->bool)->bool)->num)
                {(t:A->bool) | (t:A->bool) SUBSET
                               (x:A) INSERT ((u:A->bool) DELETE (x:A)) /\
                               (s:A->bool) SUBSET (t:A->bool) /\
                               (EVEN:num->bool)
                               ((CARD:(A->bool)->num) (t:A->bool))} =
                (CARD:((A->bool)->bool)->num)
                {(t:A->bool) | (t:A->bool) SUBSET
                               (x:A) INSERT ((u:A->bool) DELETE (x:A)) /\
                               (s:A->bool) SUBSET (t:A->bool) /\
                               (ODD:num->bool)
                               ((CARD:(A->bool)->num) (t:A->bool))} [35]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ABBREV_TAC (parse_term "v:A->bool = u DELETE x")),15,14,13,12,16;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (SET_RULE (parse_term "~((x:A) IN (u DELETE x))"))),15,14,13,12,35;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) SUBST_ALL_TAC
     (MATCH_MP (SET_RULE (parse_term "x IN s ==> s = x INSERT (s DELETE x)"))))),4,7,6,10,9,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "x:A") STRIP_ASSUME_TAC)),4,7,6,8;
      (FINITE:(A->bool)->bool) (u:A->bool) /\
      (s:A->bool) SUBSET (u:A->bool) /\
      (?(a:A). (a:A) IN (u:A->bool) /\ ~((a:A) IN (s:A->bool)))
      ==> (CARD:((A->bool)->bool)->num)
          {(t:A->bool) | (t:A->bool) SUBSET (u:A->bool) /\
                         (s:A->bool) SUBSET (t:A->bool) /\
                         (EVEN:num->bool)
                         ((CARD:(A->bool)->num) (t:A->bool))} =
          (CARD:((A->bool)->bool)->num)
          {(t:A->bool) | (t:A->bool) SUBSET (u:A->bool) /\
                         (s:A->bool) SUBSET (t:A->bool) /\
                         (ODD:num->bool)
                         ((CARD:(A->bool)->num) (t:A->bool))} [36]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))),4,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [PSUBSET_ALT]),4,36;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (WF_INDUCT_TAC (parse_term "CARD(u:A->bool)")),3;
  !(s:A->bool) (u:A->bool).
      (FINITE:(A->bool)->bool) (u:A->bool) /\
      (s:A->bool) PSUBSET (u:A->bool)
      ==> (CARD:((A->bool)->bool)->num)
          {(t:A->bool) | (t:A->bool) SUBSET (u:A->bool) /\
                         (s:A->bool) SUBSET (t:A->bool) /\
                         (EVEN:num->bool)
                         ((CARD:(A->bool)->num) (t:A->bool))} =
          (CARD:((A->bool)->bool)->num)
          {(t:A->bool) | (t:A->bool) SUBSET (u:A->bool) /\
                         (s:A->bool) SUBSET (t:A->bool) /\
                         (ODD:num->bool)
                         ((CARD:(A->bool)->num) (t:A->bool))} [37]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a /\\ b /\\ c <=> b /\\ a /\\ c")]),37;
|miz}));;

let SUM_ALTERNATING_CANCELS = Miz3_inline.prove
 (`!s:A->bool f.
        FINITE s /\
        CARD {x | x IN s /\ EVEN(f x)} = CARD {x | x IN s /\ ODD(f x)}
        ==> sum s (\x. (-- &1) pow (f x)) = &0`,
  ("@binding:100/inclusion_exclusion.ml:295:4:SUM_ALTERNATING_CANCELS:0", {miz|!(s:A->bool) (f:A->num).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (CARD:(A->bool)->num)
    {(x:A) | (x:A) IN (s:A->bool) /\
             (EVEN:num->bool) ((f:A->num) (x:A))} =
    (CARD:(A->bool)->num)
    {(x:A) | (x:A) IN (s:A->bool) /\ (ODD:num->bool) ((f:A->num) (x:A))}
    ==> (sum:(A->bool)->(A->real)->real) (s:A->bool)
        (\(x:A).
             (real_pow:real->num->real)
             ((real_neg:real->real) ((real_of_num:num->real)1))
             ((f:A->num) (x:A))) =
        (real_of_num:num->real)0 [1]
proof
  !(s:A->bool) (f:A->num).
      (CARD:(A->bool)->num)
      {(x:A) | (x:A) IN (s:A->bool) /\
               (EVEN:num->bool) ((f:A->num) (x:A))} =
      (CARD:(A->bool)->num)
      {(x:A) | (x:A) IN (s:A->bool) /\
               (ODD:num->bool) ((f:A->num) (x:A))}
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (sum:(A->bool)->(A->real)->real) (s:A->bool)
          (\(x:A).
               (real_pow:real->num->real)
               ((real_neg:real->real) ((real_of_num:num->real)1))
               ((f:A->num) (x:A))) =
          (real_of_num:num->real)0 [2]
  proof
    let s be A->bool;
    let f be A->num;
    assume (CARD:(A->bool)->num)
           {(x:A) | (x:A) IN (s:A->bool) /\
                    (EVEN:num->bool) ((f:A->num) (x:A))} =
           (CARD:(A->bool)->num)
           {(x:A) | (x:A) IN (s:A->bool) /\
                    (ODD:num->bool) ((f:A->num) (x:A))} [3];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [4];
    (!(x:A).
         ~(((x:A) IN (s:A->bool) /\
            (EVEN:num->bool) ((f:A->num) (x:A))) /\
           (x:A) IN (s:A->bool) /\
           ~(EVEN:num->bool) ((f:A->num) (x:A)))) /\
    (!(x:A).
         ((x:A) IN (s:A->bool) /\ (EVEN:num->bool) ((f:A->num) (x:A)) \/
          (x:A) IN (s:A->bool) /\ ~(EVEN:num->bool) ((f:A->num) (x:A))) =
         ((x:A) IN (s:A->bool))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (MESON_TAC []),4,3;
    (!(x:A).
         ~(((x:A) IN (s:A->bool) /\
            (EVEN:num->bool) ((f:A->num) (x:A))) /\
           (x:A) IN (s:A->bool) /\
           (ODD:num->bool) ((f:A->num) (x:A)))) /\
    (!(x:A).
         ((x:A) IN (s:A->bool) /\ (EVEN:num->bool) ((f:A->num) (x:A)) \/
          (x:A) IN (s:A->bool) /\ (ODD:num->bool) ((f:A->num) (x:A))) =
         ((x:A) IN (s:A->bool))) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM NOT_EVEN]),4,3,5;
    ((((/\) :bool->bool->bool) ((FINITE :(A->bool)->bool) (s :A->bool)))
    ((((/\) :bool->bool->bool)
     ((((=) :(A->bool)->(A->bool)->bool)
       ((((INTER) :(A->bool)->(A->bool)->A->bool)
         ((GSPEC :(A->bool)->A->bool)
          (\(v :A).
           (((?) :(A->bool)->bool)
            (\(x :A).
             ((((SETSPEC :A->bool->A->bool) (v :A))
               ((((/\) :bool->bool->bool)
                 ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                ((EVEN :num->bool) ((f :A->num) (x :A))))) (x :A)))))))
        ((GSPEC :(A->bool)->A->bool)
         (\(v :A).
          (((?) :(A->bool)->bool)
           (\(x :A).
            ((((SETSPEC :A->bool->A->bool) (v :A))
              ((((/\) :bool->bool->bool)
                ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
               ((ODD :num->bool) ((f :A->num) (x :A))))) (x :A))))))))
      (EMPTY :A->bool)))
    ((((=) :(A->bool)->(A->bool)->bool)
      ((((UNION) :(A->bool)->(A->bool)->A->bool)
        ((GSPEC :(A->bool)->A->bool)
         (\(v :A).
          (((?) :(A->bool)->bool)
           (\(x :A).
            ((((SETSPEC :A->bool->A->bool) (v :A))
              ((((/\) :bool->bool->bool)
                ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
               ((EVEN :num->bool) ((f :A->num) (x :A))))) (x :A)))))))
       ((GSPEC :(A->bool)->A->bool)
        (\(v :A).
         (((?) :(A->bool)->bool)
          (\(x :A).
           ((((SETSPEC :A->bool->A->bool) (v :A))
             ((((/\) :bool->bool->bool)
               ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
              ((ODD :num->bool) ((f :A->num) (x :A))))) (x :A))))))))
     (s :A->bool)))) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [EXTENSION; IN_ELIM_THM; IN_INTER; IN_UNION; NOT_IN_EMPTY]),4,3,6;
    (real_add:real->real->real)
    ((sum:(A->bool)->(A->real)->real)
     {(x:A) | (x:A) IN (s:A->bool) /\
              (EVEN:num->bool) ((f:A->num) (x:A))}
    (\(x:A).
         (real_pow:real->num->real)
         ((real_neg:real->real) ((real_of_num:num->real)1))
         ((f:A->num) (x:A))))
    ((sum:(A->bool)->(A->real)->real)
     {(x:A) | (x:A) IN (s:A->bool) /\
              (ODD:num->bool) ((f:A->num) (x:A))}
    (\(x:A).
         (real_pow:real->num->real)
         ((real_neg:real->real) ((real_of_num:num->real)1))
         ((f:A->num) (x:A)))) =
    (sum:(A->bool)->(A->real)->real) (s:A->bool)
    (\(x:A).
         (real_pow:real->num->real)
         ((real_neg:real->real) ((real_of_num:num->real)1))
         ((f:A->num) (x:A))) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUM_UNION_EQ),4,3,7;
    (sum:(A->bool)->(A->real)->real) (s:A->bool)
    (\(x:A).
         (real_pow:real->num->real)
         ((real_neg:real->real) ((real_of_num:num->real)1))
         ((f:A->num) (x:A))) =
    (real_add:real->real->real)
    ((sum:(A->bool)->(A->real)->real)
     {(x:A) | (x:A) IN (s:A->bool) /\
              (EVEN:num->bool) ((f:A->num) (x:A))}
    (\(x:A).
         (real_pow:real->num->real)
         ((real_neg:real->real) ((real_of_num:num->real)1))
         ((f:A->num) (x:A))))
    ((sum:(A->bool)->(A->real)->real)
     {(x:A) | (x:A) IN (s:A->bool) /\
              (ODD:num->bool) ((f:A->num) (x:A))}
    (\(x:A).
         (real_pow:real->num->real)
         ((real_neg:real->real) ((real_of_num:num->real)1))
         ((f:A->num) (x:A)))) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC SYM_CONV),4,3,8;
    (real_add:real->real->real)
    ((sum:(A->bool)->(A->real)->real)
     {(x:A) | (x:A) IN (s:A->bool) /\
              (EVEN:num->bool) ((f:A->num) (x:A))}
    (\(x:A).
         (real_pow:real->num->real)
         ((real_neg:real->real) ((real_of_num:num->real)1))
         ((f:A->num) (x:A))))
    ((sum:(A->bool)->(A->real)->real)
     {(x:A) | (x:A) IN (s:A->bool) /\
              (ODD:num->bool) ((f:A->num) (x:A))}
    (\(x:A).
         (real_pow:real->num->real)
         ((real_neg:real->real) ((real_of_num:num->real)1))
         ((f:A->num) (x:A)))) =
    (real_of_num:num->real)0 [10] by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC
  [REAL_POW_NEG;
  REAL_POW_ONE;
  GSYM NOT_EVEN;
  SUM_CONST;
  FINITE_RESTRICT;
  REAL_ARITH (parse_term "x * &1 + x * -- &1 = &0")]),4,3;
    ((((/\) :bool->bool->bool)
      ((((=) :real->real->bool)
        (((sum :(A->bool)->(A->real)->real) (s :A->bool))
         (\(x :A).
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((f :A->num) (x :A))))))
       (((real_add :real->real->real)
         (((sum :(A->bool)->(A->real)->real)
           ((GSPEC :(A->bool)->A->bool)
            (\(v :A).
             (((?) :(A->bool)->bool)
              (\(x :A).
               ((((SETSPEC :A->bool->A->bool) (v :A))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                  ((EVEN :num->bool) ((f :A->num) (x :A))))) (x :A)))))))
          (\(x :A).
           (((real_pow :real->num->real)
             ((real_neg :real->real)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((f :A->num) (x :A))))))
        (((sum :(A->bool)->(A->real)->real)
          ((GSPEC :(A->bool)->A->bool)
           (\(v :A).
            (((?) :(A->bool)->bool)
             (\(x :A).
              ((((SETSPEC :A->bool->A->bool) (v :A))
                ((((/\) :bool->bool->bool)
                  ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                 ((ODD :num->bool) ((f :A->num) (x :A))))) (x :A)))))))
         (\(x :A).
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((f :A->num) (x :A))))))))
     ((((=) :real->real->bool)
       (((real_add :real->real->real)
         (((sum :(A->bool)->(A->real)->real)
           ((GSPEC :(A->bool)->A->bool)
            (\(v :A).
             (((?) :(A->bool)->bool)
              (\(x :A).
               ((((SETSPEC :A->bool->A->bool) (v :A))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                  ((EVEN :num->bool) ((f :A->num) (x :A))))) (x :A)))))))
          (\(x :A).
           (((real_pow :real->num->real)
             ((real_neg :real->real)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((f :A->num) (x :A))))))
        (((sum :(A->bool)->(A->real)->real)
          ((GSPEC :(A->bool)->A->bool)
           (\(v :A).
            (((?) :(A->bool)->bool)
             (\(x :A).
              ((((SETSPEC :A->bool->A->bool) (v :A))
                ((((/\) :bool->bool->bool)
                  ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                 ((ODD :num->bool) ((f :A->num) (x :A))))) (x :A)))))))
         (\(x :A).
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((f :A->num) (x :A)))))))
      ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,9,10;
    ?(y:real).
        (sum:(A->bool)->(A->real)->real) (s:A->bool)
        (\(x:A).
             (real_pow:real->num->real)
             ((real_neg:real->real) ((real_of_num:num->real)1))
             ((f:A->num) (x:A))) =
        (y:real) /\
        (y:real) = (real_of_num:num->real)0 [12]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "sum {x | x IN s /\\ EVEN(f x)} (\\x. (-- &1) pow (f x)) +\n              sum {x:A | x IN s /\\ ODD(f x)} (\\x. (-- &1) pow (f x))")),4,3,11;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_TRANS),4,3,12;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence a general "Moebius inversion" inclusion-exclusion principle.        *)
(* This "symmetric" form is from Ira Gessel: "Symmetric Inclusion-Exclusion" *)
(* ------------------------------------------------------------------------- *)

let INCLUSION_EXCLUSION_SYMMETRIC = Miz3_inline.prove
 (`!f g:(A->bool)->real.
    (!s. FINITE s
         ==> g(s) = sum {t | t SUBSET s} (\t. (-- &1) pow (CARD t) * f(t)))
    ==> !s. FINITE s
            ==> f(s) = sum {t | t SUBSET s} (\t. (-- &1) pow (CARD t) * g(t))`,
  ("@binding:100/inclusion_exclusion.ml:316:4:INCLUSION_EXCLUSION_SYMMETRIC:0", {miz|(((!) :(((A->bool)->real)->bool)->bool)
 (\(f :(A->bool)->real).
  (((!) :(((A->bool)->real)->bool)->bool)
   (\(g :(A->bool)->real).
    ((((==>) :bool->bool->bool)
      (((!) :((A->bool)->bool)->bool)
       (\(s :A->bool).
        ((((==>) :bool->bool->bool)
          ((FINITE :(A->bool)->bool) (s :A->bool)))
         ((((=) :real->real->bool) ((g :(A->bool)->real) (s :A->bool)))
          (((sum :((A->bool)->bool)->((A->bool)->real)->real)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :((A->bool)->bool)->bool)
               (\(t :A->bool).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                    (t :A->bool)) (s :A->bool))) (t :A->bool)))))))
           (\(t :A->bool).
            (((real_mul :real->real->real)
              (((real_pow :real->num->real)
                ((real_neg :real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((CARD :(A->bool)->num) (t :A->bool))))
             ((f :(A->bool)->real) (t :A->bool))))))))))
     (((!) :((A->bool)->bool)->bool)
      (\(s :A->bool).
       ((((==>) :bool->bool->bool)
         ((FINITE :(A->bool)->bool) (s :A->bool)))
        ((((=) :real->real->bool) ((f :(A->bool)->real) (s :A->bool)))
         (((sum :((A->bool)->bool)->((A->bool)->real)->real)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :((A->bool)->bool)->bool)
              (\(t :A->bool).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                  (v :A->bool))
                 ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                  (s :A->bool))) (t :A->bool)))))))
          (\(t :A->bool).
           (((real_mul :real->real->real)
             (((real_pow :real->num->real)
               ((real_neg :real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((CARD :(A->bool)->num) (t :A->bool))))
            ((g :(A->bool)->real) (t :A->bool)))))))))))))) [1]
proof
  (((!) :(((A->bool)->real)->bool)->bool)
   (\(f :(A->bool)->real).
    (((!) :(((A->bool)->real)->bool)->bool)
     (\(g :(A->bool)->real).
      (((!) :((A->bool)->bool)->bool)
       (\(s :A->bool).
        ((((==>) :bool->bool->bool)
          ((FINITE :(A->bool)->bool) (s :A->bool)))
         ((((==>) :bool->bool->bool)
           (((!) :((A->bool)->bool)->bool)
            (\(s :A->bool).
             ((((==>) :bool->bool->bool)
               ((FINITE :(A->bool)->bool) (s :A->bool)))
              ((((=) :real->real->bool)
                ((g :(A->bool)->real) (s :A->bool)))
               (((sum :((A->bool)->bool)->((A->bool)->real)->real)
                 ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                  (\(v :A->bool).
                   (((?) :((A->bool)->bool)->bool)
                    (\(t :A->bool).
                     ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                        (v :A->bool))
                       ((((SUBSET) :(A->bool)->(A->bool)->bool)
                         (t :A->bool)) (s :A->bool))) (t :A->bool)))))))
                (\(t :A->bool).
                 (((real_mul :real->real->real)
                   (((real_pow :real->num->real)
                     ((real_neg :real->real)
                      ((real_of_num :num->real)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    ((CARD :(A->bool)->num) (t :A->bool))))
                  ((f :(A->bool)->real) (t :A->bool))))))))))
          ((((=) :real->real->bool)
            ((f :(A->bool)->real) (s :A->bool)))
           (((sum :((A->bool)->bool)->((A->bool)->real)->real)
             ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
              (\(v :A->bool).
               (((?) :((A->bool)->bool)->bool)
                (\(t :A->bool).
                 ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                    (v :A->bool))
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (t :A->bool)) (s :A->bool))) (t :A->bool)))))))
            (\(t :A->bool).
             (((real_mul :real->real->real)
               (((real_pow :real->num->real)
                 ((real_neg :real->real)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((CARD :(A->bool)->num) (t :A->bool))))
              ((g :(A->bool)->real) (t :A->bool)))))))))))))) [2]
  proof
    let f g be (A->bool)->real;
    let s be A->bool;
    assume (FINITE:(A->bool)->bool) (s:A->bool) [3];
    assume !(s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> (g:(A->bool)->real) (s:A->bool) =
                   (sum:((A->bool)->bool)->((A->bool)->real)->real)
                   {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool)}
                   (\(t:A->bool).
                        (real_mul:real->real->real)
                        ((real_pow:real->num->real)
                         ((real_neg:real->real)
                         ((real_of_num:num->real)1))
                        ((CARD:(A->bool)->num) (t:A->bool)))
                        ((f:(A->bool)->real) (t:A->bool))) [4];
    !(x:A->bool).
        (x:A->bool) SUBSET (s:A->bool)
        ==> (real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_neg:real->real) ((real_of_num:num->real)1))
            ((CARD:(A->bool)->num) (x:A->bool)))
            ((g:(A->bool)->real) (x:A->bool)) =
            (real_mul:real->real->real)
            ((real_pow:real->num->real)
             ((real_neg:real->real) ((real_of_num:num->real)1))
            ((CARD:(A->bool)->num) (x:A->bool)))
            ((sum:((A->bool)->bool)->((A->bool)->real)->real)
             {(u:A->bool) | (u:A->bool) SUBSET (x:A->bool)}
            (\(u:A->bool).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 ((CARD:(A->bool)->num) (u:A->bool)))
                 ((f:(A->bool)->real) (u:A->bool)))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [FINITE_SUBSET]),4,3;
    !(x:A->bool).
        (x:A->bool) IN {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool)}
        ==> (\(t:A->bool).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 ((CARD:(A->bool)->num) (t:A->bool)))
                 ((g:(A->bool)->real) (t:A->bool)))
            (x:A->bool) =
            (\(t:A->bool).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 ((CARD:(A->bool)->num) (t:A->bool)))
                 ((sum:((A->bool)->bool)->((A->bool)->real)->real)
                  {(u:A->bool) | (u:A->bool) IN
                                 {(u:A->bool) | (u:A->bool) SUBSET
                                                (s:A->bool)} /\
                                 (u:A->bool) SUBSET (t:A->bool)}
                 (\(u:A->bool).
                      (real_mul:real->real->real)
                      ((real_pow:real->num->real)
                       ((real_neg:real->real)
                       ((real_of_num:num->real)1))
                      ((CARD:(A->bool)->num) (u:A->bool)))
                      ((f:(A->bool)->real) (u:A->bool)))))
            (x:A->bool) [6]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [IN_ELIM_THM;
  SET_RULE
    (parse_term "s SUBSET t ==> (u SUBSET t /\\ u SUBSET s <=> u SUBSET s)")])),4,3,5;
    ((((=) :real->real->bool)
      (((sum :((A->bool)->bool)->((A->bool)->real)->real)
        ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
         (\(v :A->bool).
          (((?) :((A->bool)->bool)->bool)
           (\(t :A->bool).
            ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
               (v :A->bool))
              ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
               (s :A->bool))) (t :A->bool)))))))
       (\(t :A->bool).
        (((real_mul :real->real->real)
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((CARD :(A->bool)->num) (t :A->bool))))
         ((g :(A->bool)->real) (t :A->bool))))))
     (((sum :((A->bool)->bool)->((A->bool)->real)->real)
       ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
        (\(v :A->bool).
         (((?) :((A->bool)->bool)->bool)
          (\(t :A->bool).
           ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
             ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
              (s :A->bool))) (t :A->bool)))))))
      (\(t :A->bool).
       (((real_mul :real->real->real)
         (((real_pow :real->num->real)
           ((real_neg :real->real)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((CARD :(A->bool)->num) (t :A->bool))))
        (((sum :((A->bool)->bool)->((A->bool)->real)->real)
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :((A->bool)->bool)->bool)
             (\(u :A->bool).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                 (v :A->bool))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                    (u :A->bool))
                   ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                    (\(v :A->bool).
                     (((?) :((A->bool)->bool)->bool)
                      (\(u :A->bool).
                       ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                          (v :A->bool))
                         ((((SUBSET) :(A->bool)->(A->bool)->bool)
                           (u :A->bool)) (s :A->bool))) (u :A->bool))))))))
                 ((((SUBSET) :(A->bool)->(A->bool)->bool) (u :A->bool))
                  (t :A->bool)))) (u :A->bool)))))))
         (\(u :A->bool).
          (((real_mul :real->real->real)
            (((real_pow :real->num->real)
              ((real_neg :real->real)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((CARD :(A->bool)->num) (u :A->bool))))
           ((f :(A->bool)->real) (u :A->bool))))))))) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUM_EQ),4,3,6;
    !(u:A->bool).
        (u:A->bool) IN {(u:A->bool) | (u:A->bool) SUBSET (s:A->bool)}
        ==> (\(u:A->bool).
                 (real_mul:real->real->real)
                 ((sum:((A->bool)->bool)->((A->bool)->real)->real)
                  {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                                 (u:A->bool) SUBSET (t:A->bool)}
                 (\(t:A->bool).
                      (real_pow:real->num->real)
                      ((real_neg:real->real)
                      ((real_of_num:num->real)1))
                      ((CARD:(A->bool)->num) (t:A->bool))))
                 ((real_mul:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_neg:real->real) ((real_of_num:num->real)1))
                  ((CARD:(A->bool)->num) (u:A->bool)))
                 ((f:(A->bool)->real) (u:A->bool))))
            (u:A->bool) =
            (\(u:A->bool).
                 if (u:A->bool) = (s:A->bool)
                 then (f:(A->bool)->real) (s:A->bool)
                 else (real_of_num:num->real)0)
            (u:A->bool) [8]
    proof
      let u be A->bool;
      (u:A->bool) SUBSET (s:A->bool)
      ==> (real_mul:real->real->real)
          ((sum:((A->bool)->bool)->((A->bool)->real)->real)
           {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                          (u:A->bool) SUBSET (t:A->bool)}
          (\(t:A->bool).
               (real_pow:real->num->real)
               ((real_neg:real->real) ((real_of_num:num->real)1))
               ((CARD:(A->bool)->num) (t:A->bool))))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
           ((CARD:(A->bool)->num) (u:A->bool)))
          ((f:(A->bool)->real) (u:A->bool))) =
          (if (u:A->bool) = (s:A->bool)
           then (f:(A->bool)->real) (s:A->bool)
           else (real_of_num:num->real)0) [9]
      proof
        assume (u:A->bool) SUBSET (s:A->bool) [10];
        (u:A->bool) = (s:A->bool)
        ==> (real_mul:real->real->real)
            ((sum:((A->bool)->bool)->((A->bool)->real)->real)
             {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                            (u:A->bool) SUBSET (t:A->bool)}
            (\(t:A->bool).
                 (real_pow:real->num->real)
                 ((real_neg:real->real) ((real_of_num:num->real)1))
                 ((CARD:(A->bool)->num) (t:A->bool))))
            ((real_mul:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             ((CARD:(A->bool)->num) (u:A->bool)))
            ((f:(A->bool)->real) (u:A->bool))) =
            (f:(A->bool)->real) (s:A->bool) [11]
        proof
          assume (u:A->bool) = (s:A->bool) [12];
          (real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_neg:real->real) ((real_of_num:num->real)1))
          ((CARD:(A->bool)->num) (s:A->bool) +
           (CARD:(A->bool)->num) (s:A->bool)))
          ((f:(A->bool)->real) (s:A->bool)) =
          (f:(A->bool)->real) (s:A->bool) [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [REAL_POW_NEG; EVEN_ADD; REAL_POW_ONE; REAL_MUL_LID]),4,3,10,12;
          (real_mul:real->real->real)
          ((sum:((A->bool)->bool)->((A->bool)->real)->real)
           {(s:A->bool)}
          (\(t:A->bool).
               (real_pow:real->num->real)
               ((real_neg:real->real) ((real_of_num:num->real)1))
               ((CARD:(A->bool)->num) (t:A->bool))))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
           ((CARD:(A->bool)->num) (s:A->bool)))
          ((f:(A->bool)->real) (s:A->bool))) =
          (f:(A->bool)->real) (s:A->bool) [14]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [SUM_SING; REAL_MUL_ASSOC; GSYM REAL_POW_ADD]),4,3,10,12,13;
          (real_mul:real->real->real)
          ((sum:((A->bool)->bool)->((A->bool)->real)->real)
           {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                          (s:A->bool) SUBSET (t:A->bool)}
          (\(t:A->bool).
               (real_pow:real->num->real)
               ((real_neg:real->real) ((real_of_num:num->real)1))
               ((CARD:(A->bool)->num) (t:A->bool))))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
           ((CARD:(A->bool)->num) (s:A->bool)))
          ((f:(A->bool)->real) (s:A->bool))) =
          (f:(A->bool)->real) (s:A->bool) [15]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [SUBSET_ANTISYM_EQ; SET_RULE (parse_term "{x | x = a} = {a}")]),4,3,10,12,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,10,12,15;
        ~((u:A->bool) = (s:A->bool))
        ==> (real_mul:real->real->real)
            ((sum:((A->bool)->bool)->((A->bool)->real)->real)
             {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                            (u:A->bool) SUBSET (t:A->bool)}
            (\(t:A->bool).
                 (real_pow:real->num->real)
                 ((real_neg:real->real) ((real_of_num:num->real)1))
                 ((CARD:(A->bool)->num) (t:A->bool))))
            ((real_mul:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             ((CARD:(A->bool)->num) (u:A->bool)))
            ((f:(A->bool)->real) (u:A->bool))) =
            (real_of_num:num->real)0 [16]
        proof
          assume ~((u:A->bool) = (s:A->bool)) [17];
          (FINITE:(A->bool)->bool) (s:A->bool) /\
          (u:A->bool) PSUBSET (s:A->bool) [18]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM SET_TAC []),4,3,10,17;
          (CARD:((A->bool)->bool)->num)
          {(t:A->bool) | (u:A->bool) SUBSET (t:A->bool) /\
                         (t:A->bool) SUBSET (s:A->bool) /\
                         (EVEN:num->bool)
                         ((CARD:(A->bool)->num) (t:A->bool))} =
          (CARD:((A->bool)->bool)->num)
          {(t:A->bool) | (u:A->bool) SUBSET (t:A->bool) /\
                         (t:A->bool) SUBSET (s:A->bool) /\
                         (ODD:num->bool)
                         ((CARD:(A->bool)->num) (t:A->bool))} [19]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC CARD_SUBSUPERSETS_EVEN_ODD),4,3,10,17,18;
          (CARD:((A->bool)->bool)->num)
          {(t:A->bool) | ((t:A->bool) SUBSET (s:A->bool) /\
                          (u:A->bool) SUBSET (t:A->bool)) /\
                         (EVEN:num->bool)
                         ((CARD:(A->bool)->num) (t:A->bool))} =
          (CARD:((A->bool)->bool)->num)
          {(t:A->bool) | ((t:A->bool) SUBSET (s:A->bool) /\
                          (u:A->bool) SUBSET (t:A->bool)) /\
                         (ODD:num->bool)
                         ((CARD:(A->bool)->num) (t:A->bool))} [20]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "(a /\\ b) /\\ c <=> b /\\ a /\\ c")]),4,3,10,17,19;
          ((((/\) :bool->bool->bool)
            ((FINITE :((A->bool)->bool)->bool)
             ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
              (\(v :A->bool).
               (((?) :((A->bool)->bool)->bool)
                (\(t :A->bool).
                 ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                    (v :A->bool))
                   ((((/\) :bool->bool->bool)
                     ((((SUBSET) :(A->bool)->(A->bool)->bool)
                       (t :A->bool)) (s :A->bool)))
                    ((((SUBSET) :(A->bool)->(A->bool)->bool)
                      (u :A->bool)) (t :A->bool)))) (t :A->bool))))))))
           ((((=) :num->num->bool)
             ((CARD :((A->bool)->bool)->num)
              ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
               (\(v :A->bool).
                (((?) :((A->bool)->bool)->bool)
                 (\(t :A->bool).
                  ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                     (v :A->bool))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                        (t :A->bool))
                       ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                        (\(v :A->bool).
                         (((?) :((A->bool)->bool)->bool)
                          (\(t :A->bool).
                           ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                              (v :A->bool))
                             ((((/\) :bool->bool->bool)
                               ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                 (t :A->bool)) (s :A->bool)))
                              ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                (u :A->bool)) (t :A->bool))))
                            (t :A->bool))))))))
                     ((EVEN :num->bool)
                      ((CARD :(A->bool)->num) (t :A->bool)))))
                   (t :A->bool))))))))
            ((CARD :((A->bool)->bool)->num)
             ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
              (\(v :A->bool).
               (((?) :((A->bool)->bool)->bool)
                (\(t :A->bool).
                 ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                    (v :A->bool))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                       (t :A->bool))
                      ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                       (\(v :A->bool).
                        (((?) :((A->bool)->bool)->bool)
                         (\(t :A->bool).
                          ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                             (v :A->bool))
                            ((((/\) :bool->bool->bool)
                              ((((SUBSET) :(A->bool)->(A->bool)->bool)
                                (t :A->bool)) (s :A->bool)))
                             ((((SUBSET) :(A->bool)->(A->bool)->bool)
                               (u :A->bool)) (t :A->bool))))
                           (t :A->bool))))))))
                    ((ODD :num->bool)
                     ((CARD :(A->bool)->num) (t :A->bool)))))
                  (t :A->bool))))))))) [21]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_SUBSETS_RESTRICT; IN_ELIM_THM]),4,3,10,17,20;
          (sum:((A->bool)->bool)->((A->bool)->real)->real)
          {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                         (u:A->bool) SUBSET (t:A->bool)}
          (\(t:A->bool).
               (real_pow:real->num->real)
               ((real_neg:real->real) ((real_of_num:num->real)1))
               ((CARD:(A->bool)->num) (t:A->bool))) =
          (real_of_num:num->real)0 [22]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC SUM_ALTERNATING_CANCELS),4,3,10,17,21;
          (sum:((A->bool)->bool)->((A->bool)->real)->real)
          {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                         (u:A->bool) SUBSET (t:A->bool)}
          (\(t:A->bool).
               (real_pow:real->num->real)
               ((real_neg:real->real) ((real_of_num:num->real)1))
               ((CARD:(A->bool)->num) (t:A->bool))) =
          (real_of_num:num->real)0 \/
          (real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
          ((CARD:(A->bool)->num) (u:A->bool)) =
          (real_of_num:num->real)0 \/
          (f:(A->bool)->real) (u:A->bool) = (real_of_num:num->real)0 [23]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REPEAT DISJ1_TAC),4,3,10,17,22;
          (real_mul:real->real->real)
          ((sum:((A->bool)->bool)->((A->bool)->real)->real)
           {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                          (u:A->bool) SUBSET (t:A->bool)}
          (\(t:A->bool).
               (real_pow:real->num->real)
               ((real_neg:real->real) ((real_of_num:num->real)1))
               ((CARD:(A->bool)->num) (t:A->bool))))
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
           ((CARD:(A->bool)->num) (u:A->bool)))
          ((f:(A->bool)->real) (u:A->bool))) =
          (real_of_num:num->real)0 [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_ENTIRE]),4,3,10,17,23;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,10,17,24;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),4,3,10,11,16;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_ELIM_THM])),4,3,9;
    !(x:A->bool).
        (x:A->bool) IN {(u:A->bool) | (u:A->bool) SUBSET (s:A->bool)}
        ==> (\(u:A->bool).
                 (real_mul:real->real->real)
                 ((sum:((A->bool)->bool)->((A->bool)->real)->real)
                  {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                                 (u:A->bool) SUBSET (t:A->bool)}
                 (\(t:A->bool).
                      (real_pow:real->num->real)
                      ((real_neg:real->real)
                      ((real_of_num:num->real)1))
                      ((CARD:(A->bool)->num) (t:A->bool))))
                 ((real_mul:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_neg:real->real) ((real_of_num:num->real)1))
                  ((CARD:(A->bool)->num) (u:A->bool)))
                 ((f:(A->bool)->real) (u:A->bool))))
            (x:A->bool) =
            (\(u:A->bool).
                 if (u:A->bool) = (s:A->bool)
                 then (f:(A->bool)->real) (s:A->bool)
                 else (real_of_num:num->real)0)
            (x:A->bool) [25]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "u:A->bool"))),4,3,8;
    ((((=) :real->real->bool)
      (((sum :((A->bool)->bool)->((A->bool)->real)->real)
        ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
         (\(v :A->bool).
          (((?) :((A->bool)->bool)->bool)
           (\(u :A->bool).
            ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
               (v :A->bool))
              ((((SUBSET) :(A->bool)->(A->bool)->bool) (u :A->bool))
               (s :A->bool))) (u :A->bool)))))))
       (\(u :A->bool).
        (((real_mul :real->real->real)
          (((sum :((A->bool)->bool)->((A->bool)->real)->real)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :((A->bool)->bool)->bool)
               (\(t :A->bool).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((/\) :bool->bool->bool)
                    ((((SUBSET) :(A->bool)->(A->bool)->bool)
                      (t :A->bool)) (s :A->bool)))
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (u :A->bool)) (t :A->bool)))) (t :A->bool)))))))
           (\(t :A->bool).
            (((real_pow :real->num->real)
              ((real_neg :real->real)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((CARD :(A->bool)->num) (t :A->bool))))))
         (((real_mul :real->real->real)
           (((real_pow :real->num->real)
             ((real_neg :real->real)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((CARD :(A->bool)->num) (u :A->bool))))
          ((f :(A->bool)->real) (u :A->bool)))))))
     (((sum :((A->bool)->bool)->((A->bool)->real)->real)
       ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
        (\(v :A->bool).
         (((?) :((A->bool)->bool)->bool)
          (\(u :A->bool).
           ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
             ((((SUBSET) :(A->bool)->(A->bool)->bool) (u :A->bool))
              (s :A->bool))) (u :A->bool)))))))
      (\(u :A->bool).
       ((((COND :bool->real->real->real)
          ((((=) :(A->bool)->(A->bool)->bool) (u :A->bool))
           (s :A->bool))) ((f :(A->bool)->real) (s :A->bool)))
        ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))) [26]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUM_EQ),4,3,25;
    (sum:((A->bool)->bool)->((A->bool)->real)->real)
    {(u:A->bool) | (u:A->bool) SUBSET (s:A->bool)}
    (\(u:A->bool).
         if (u:A->bool) = (s:A->bool)
         then (f:(A->bool)->real) (s:A->bool)
         else (real_of_num:num->real)0) =
    (f:(A->bool)->real) (s:A->bool) [27]
      by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [SUM_DELTA; IN_ELIM_THM; SUBSET_REFL]),4,3;
    ((((/\) :bool->bool->bool)
      ((((=) :real->real->bool)
        (((sum :((A->bool)->bool)->((A->bool)->real)->real)
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :((A->bool)->bool)->bool)
             (\(u :A->bool).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                 (v :A->bool))
                ((((SUBSET) :(A->bool)->(A->bool)->bool) (u :A->bool))
                 (s :A->bool))) (u :A->bool)))))))
         (\(u :A->bool).
          (((real_mul :real->real->real)
            (((sum :((A->bool)->bool)->((A->bool)->real)->real)
              ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
               (\(v :A->bool).
                (((?) :((A->bool)->bool)->bool)
                 (\(t :A->bool).
                  ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                     (v :A->bool))
                    ((((/\) :bool->bool->bool)
                      ((((SUBSET) :(A->bool)->(A->bool)->bool)
                        (t :A->bool)) (s :A->bool)))
                     ((((SUBSET) :(A->bool)->(A->bool)->bool)
                       (u :A->bool)) (t :A->bool)))) (t :A->bool)))))))
             (\(t :A->bool).
              (((real_pow :real->num->real)
                ((real_neg :real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((CARD :(A->bool)->num) (t :A->bool))))))
           (((real_mul :real->real->real)
             (((real_pow :real->num->real)
               ((real_neg :real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((CARD :(A->bool)->num) (u :A->bool))))
            ((f :(A->bool)->real) (u :A->bool)))))))
       (((sum :((A->bool)->bool)->((A->bool)->real)->real)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :((A->bool)->bool)->bool)
            (\(u :A->bool).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                (v :A->bool))
               ((((SUBSET) :(A->bool)->(A->bool)->bool) (u :A->bool))
                (s :A->bool))) (u :A->bool)))))))
        (\(u :A->bool).
         ((((COND :bool->real->real->real)
            ((((=) :(A->bool)->(A->bool)->bool) (u :A->bool))
             (s :A->bool))) ((f :(A->bool)->real) (s :A->bool)))
          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num))))))))
     ((((=) :real->real->bool)
       (((sum :((A->bool)->bool)->((A->bool)->real)->real)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :((A->bool)->bool)->bool)
            (\(u :A->bool).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                (v :A->bool))
               ((((SUBSET) :(A->bool)->(A->bool)->bool) (u :A->bool))
                (s :A->bool))) (u :A->bool)))))))
        (\(u :A->bool).
         ((((COND :bool->real->real->real)
            ((((=) :(A->bool)->(A->bool)->bool) (u :A->bool))
             (s :A->bool))) ((f :(A->bool)->real) (s :A->bool)))
          ((real_of_num :num->real) ((NUMERAL :num->num) (_0 :num)))))))
      ((f :(A->bool)->real) (s :A->bool)))) [28]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,26,27;
    ?(y:real).
        (sum:((A->bool)->bool)->((A->bool)->real)->real)
        {(u:A->bool) | (u:A->bool) SUBSET (s:A->bool)}
        (\(u:A->bool).
             (real_mul:real->real->real)
             ((sum:((A->bool)->bool)->((A->bool)->real)->real)
              {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                             (u:A->bool) SUBSET (t:A->bool)}
             (\(t:A->bool).
                  (real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                  ((CARD:(A->bool)->num) (t:A->bool))))
             ((real_mul:real->real->real)
              ((real_pow:real->num->real)
               ((real_neg:real->real) ((real_of_num:num->real)1))
              ((CARD:(A->bool)->num) (u:A->bool)))
             ((f:(A->bool)->real) (u:A->bool)))) =
        (y:real) /\
        (y:real) = (f:(A->bool)->real) (s:A->bool) [29]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "sum {u | u SUBSET s} (\\u:A->bool. if u = s then f(s) else &0)")),4,3,28;
    (sum:((A->bool)->bool)->((A->bool)->real)->real)
    {(u:A->bool) | (u:A->bool) SUBSET (s:A->bool)}
    (\(u:A->bool).
         (real_mul:real->real->real)
         ((sum:((A->bool)->bool)->((A->bool)->real)->real)
          {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool) /\
                         (u:A->bool) SUBSET (t:A->bool)}
         (\(t:A->bool).
              (real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
              ((CARD:(A->bool)->num) (t:A->bool))))
         ((real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_neg:real->real) ((real_of_num:num->real)1))
          ((CARD:(A->bool)->num) (u:A->bool)))
         ((f:(A->bool)->real) (u:A->bool)))) =
    (f:(A->bool)->real) (s:A->bool) [30]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_TRANS),4,3,29;
    (sum:((A->bool)->bool)->((A->bool)->real)->real)
    {(u:A->bool) | (u:A->bool) SUBSET (s:A->bool)}
    (\(u:A->bool).
         (sum:((A->bool)->bool)->((A->bool)->real)->real)
         {(t:A->bool) | (t:A->bool) IN
                        {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool)} /\
                        (u:A->bool) SUBSET (t:A->bool)}
         (\(t:A->bool).
              (real_mul:real->real->real)
              ((real_pow:real->num->real)
               ((real_neg:real->real) ((real_of_num:num->real)1))
              ((CARD:(A->bool)->num) (t:A->bool)))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real)
                ((real_neg:real->real) ((real_of_num:num->real)1))
               ((CARD:(A->bool)->num) (u:A->bool)))
              ((f:(A->bool)->real) (u:A->bool))))) =
    (f:(A->bool)->real) (s:A->bool) [31]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SUM_RMUL; IN_ELIM_THM]),4,3,30;
    ((((==>) :bool->bool->bool)
      ((((=) :real->real->bool)
        (((sum :((A->bool)->bool)->((A->bool)->real)->real)
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :((A->bool)->bool)->bool)
             (\(t :A->bool).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                 (v :A->bool))
                ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                 (s :A->bool))) (t :A->bool)))))))
         (\(t :A->bool).
          (((sum :((A->bool)->bool)->((A->bool)->real)->real)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :((A->bool)->bool)->bool)
               (\(u :A->bool).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                      (u :A->bool))
                     ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                      (\(v :A->bool).
                       (((?) :((A->bool)->bool)->bool)
                        (\(u :A->bool).
                         ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                            (v :A->bool))
                           ((((SUBSET) :(A->bool)->(A->bool)->bool)
                             (u :A->bool)) (s :A->bool))) (u :A->bool))))))))
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (u :A->bool)) (t :A->bool)))) (u :A->bool)))))))
           (\(x :A->bool).
            (((real_mul :real->real->real)
              (((real_pow :real->num->real)
                ((real_neg :real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((CARD :(A->bool)->num) (t :A->bool))))
             (((real_mul :real->real->real)
               (((real_pow :real->num->real)
                 ((real_neg :real->real)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((CARD :(A->bool)->num) (x :A->bool))))
              ((f :(A->bool)->real) (x :A->bool)))))))))
       (((sum :((A->bool)->bool)->((A->bool)->real)->real)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :((A->bool)->bool)->bool)
            (\(u :A->bool).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                (v :A->bool))
               ((((SUBSET) :(A->bool)->(A->bool)->bool) (u :A->bool))
                (s :A->bool))) (u :A->bool)))))))
        (\(u :A->bool).
         (((sum :((A->bool)->bool)->((A->bool)->real)->real)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :((A->bool)->bool)->bool)
              (\(t :A->bool).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                  (v :A->bool))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                     (t :A->bool))
                    ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                     (\(v :A->bool).
                      (((?) :((A->bool)->bool)->bool)
                       (\(t :A->bool).
                        ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                           (v :A->bool))
                          ((((SUBSET) :(A->bool)->(A->bool)->bool)
                            (t :A->bool)) (s :A->bool))) (t :A->bool))))))))
                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                    (u :A->bool)) (t :A->bool)))) (t :A->bool)))))))
          (\(t :A->bool).
           (((real_mul :real->real->real)
             (((real_pow :real->num->real)
               ((real_neg :real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((CARD :(A->bool)->num) (t :A->bool))))
            (((real_mul :real->real->real)
              (((real_pow :real->num->real)
                ((real_neg :real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((CARD :(A->bool)->num) (u :A->bool))))
             ((f :(A->bool)->real) (u :A->bool))))))))))
     ((((=) :real->real->bool)
       (((sum :((A->bool)->bool)->((A->bool)->real)->real)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :((A->bool)->bool)->bool)
            (\(u :A->bool).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                (v :A->bool))
               ((((SUBSET) :(A->bool)->(A->bool)->bool) (u :A->bool))
                (s :A->bool))) (u :A->bool)))))))
        (\(u :A->bool).
         (((sum :((A->bool)->bool)->((A->bool)->real)->real)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :((A->bool)->bool)->bool)
              (\(t :A->bool).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                  (v :A->bool))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                     (t :A->bool))
                    ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                     (\(v :A->bool).
                      (((?) :((A->bool)->bool)->bool)
                       (\(t :A->bool).
                        ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                           (v :A->bool))
                          ((((SUBSET) :(A->bool)->(A->bool)->bool)
                            (t :A->bool)) (s :A->bool))) (t :A->bool))))))))
                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                    (u :A->bool)) (t :A->bool)))) (t :A->bool)))))))
          (\(t :A->bool).
           (((real_mul :real->real->real)
             (((real_pow :real->num->real)
               ((real_neg :real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((CARD :(A->bool)->num) (t :A->bool))))
            (((real_mul :real->real->real)
              (((real_pow :real->num->real)
                ((real_neg :real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((CARD :(A->bool)->num) (u :A->bool))))
             ((f :(A->bool)->real) (u :A->bool)))))))))
      ((f :(A->bool)->real) (s :A->bool)))) [32]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN SUBST1_TAC),4,3,31;
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((FINITE :((A->bool)->bool)->bool)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :((A->bool)->bool)->bool)
              (\(t :A->bool).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                  (v :A->bool))
                 ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                  (s :A->bool))) (t :A->bool))))))))
         ((FINITE :((A->bool)->bool)->bool)
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :((A->bool)->bool)->bool)
             (\(u :A->bool).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                 (v :A->bool))
                ((((SUBSET) :(A->bool)->(A->bool)->bool) (u :A->bool))
                 (s :A->bool))) (u :A->bool)))))))))
       ((((=) :real->real->bool)
         (((sum :((A->bool)->bool)->((A->bool)->real)->real)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :((A->bool)->bool)->bool)
              (\(t :A->bool).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                  (v :A->bool))
                 ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                  (s :A->bool))) (t :A->bool)))))))
          (\(t :A->bool).
           (((sum :((A->bool)->bool)->((A->bool)->real)->real)
             ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
              (\(v :A->bool).
               (((?) :((A->bool)->bool)->bool)
                (\(u :A->bool).
                 ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                    (v :A->bool))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                       (u :A->bool))
                      ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                       (\(v :A->bool).
                        (((?) :((A->bool)->bool)->bool)
                         (\(u :A->bool).
                          ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                             (v :A->bool))
                            ((((SUBSET) :(A->bool)->(A->bool)->bool)
                              (u :A->bool)) (s :A->bool)))
                           (u :A->bool))))))))
                    ((((SUBSET) :(A->bool)->(A->bool)->bool)
                      (u :A->bool)) (t :A->bool)))) (u :A->bool)))))))
            (\(x :A->bool).
             (((real_mul :real->real->real)
               (((real_pow :real->num->real)
                 ((real_neg :real->real)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((CARD :(A->bool)->num) (t :A->bool))))
              (((real_mul :real->real->real)
                (((real_pow :real->num->real)
                  ((real_neg :real->real)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((CARD :(A->bool)->num) (x :A->bool))))
               ((f :(A->bool)->real) (x :A->bool)))))))))
        (((sum :((A->bool)->bool)->((A->bool)->real)->real)
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :((A->bool)->bool)->bool)
             (\(u :A->bool).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                 (v :A->bool))
                ((((SUBSET) :(A->bool)->(A->bool)->bool) (u :A->bool))
                 (s :A->bool))) (u :A->bool)))))))
         (\(u :A->bool).
          (((sum :((A->bool)->bool)->((A->bool)->real)->real)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :((A->bool)->bool)->bool)
               (\(t :A->bool).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                      (t :A->bool))
                     ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                      (\(v :A->bool).
                       (((?) :((A->bool)->bool)->bool)
                        (\(t :A->bool).
                         ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                            (v :A->bool))
                           ((((SUBSET) :(A->bool)->(A->bool)->bool)
                             (t :A->bool)) (s :A->bool))) (t :A->bool))))))))
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (u :A->bool)) (t :A->bool)))) (t :A->bool)))))))
           (\(t :A->bool).
            (((real_mul :real->real->real)
              (((real_pow :real->num->real)
                ((real_neg :real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((CARD :(A->bool)->num) (t :A->bool))))
             (((real_mul :real->real->real)
               (((real_pow :real->num->real)
                 ((real_neg :real->real)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((CARD :(A->bool)->num) (u :A->bool))))
              ((f :(A->bool)->real) (u :A->bool)))))))))))
     ((((=) :real->real->bool)
       (((sum :((A->bool)->bool)->((A->bool)->real)->real)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :((A->bool)->bool)->bool)
            (\(t :A->bool).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                (v :A->bool))
               ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                (s :A->bool))) (t :A->bool)))))))
        (\(t :A->bool).
         (((sum :((A->bool)->bool)->((A->bool)->real)->real)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :((A->bool)->bool)->bool)
              (\(u :A->bool).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                  (v :A->bool))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                     (u :A->bool))
                    ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                     (\(v :A->bool).
                      (((?) :((A->bool)->bool)->bool)
                       (\(u :A->bool).
                        ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                           (v :A->bool))
                          ((((SUBSET) :(A->bool)->(A->bool)->bool)
                            (u :A->bool)) (s :A->bool))) (u :A->bool))))))))
                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                    (u :A->bool)) (t :A->bool)))) (u :A->bool)))))))
          (\(x :A->bool).
           (((real_mul :real->real->real)
             (((real_pow :real->num->real)
               ((real_neg :real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((CARD :(A->bool)->num) (t :A->bool))))
            (((real_mul :real->real->real)
              (((real_pow :real->num->real)
                ((real_neg :real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((CARD :(A->bool)->num) (x :A->bool))))
             ((f :(A->bool)->real) (x :A->bool)))))))))
      ((f :(A->bool)->real) (s :A->bool)))) [33]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [FINITE_POWERSET]),4,3,32;
    (sum:((A->bool)->bool)->((A->bool)->real)->real)
    {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool)}
    (\(t:A->bool).
         (sum:((A->bool)->bool)->((A->bool)->real)->real)
         {(u:A->bool) | (u:A->bool) IN
                        {(u:A->bool) | (u:A->bool) SUBSET (s:A->bool)} /\
                        (u:A->bool) SUBSET (t:A->bool)}
         (\(x:A->bool).
              (real_mul:real->real->real)
              ((real_pow:real->num->real)
               ((real_neg:real->real) ((real_of_num:num->real)1))
              ((CARD:(A->bool)->num) (t:A->bool)))
              ((real_mul:real->real->real)
               ((real_pow:real->num->real)
                ((real_neg:real->real) ((real_of_num:num->real)1))
               ((CARD:(A->bool)->num) (x:A->bool)))
              ((f:(A->bool)->real) (x:A->bool))))) =
    (f:(A->bool)->real) (s:A->bool) [34] by MIZ3_HOL_BRANCHES [""; ""] 1 (W
  ((o) ((o) ((o) MP_TAC (PART_MATCH ((o) lhand rand) SUM_SUM_RESTRICT)) lhs)
     snd)),4,3,33;
    (sum:((A->bool)->bool)->((A->bool)->real)->real)
    {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool)}
    (\(t:A->bool).
         (real_mul:real->real->real)
         ((real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
         ((CARD:(A->bool)->num) (t:A->bool)))
         ((sum:((A->bool)->bool)->((A->bool)->real)->real)
          {(u:A->bool) | (u:A->bool) IN
                         {(u:A->bool) | (u:A->bool) SUBSET (s:A->bool)} /\
                         (u:A->bool) SUBSET (t:A->bool)}
         (\(u:A->bool).
              (real_mul:real->real->real)
              ((real_pow:real->num->real)
               ((real_neg:real->real) ((real_of_num:num->real)1))
              ((CARD:(A->bool)->num) (u:A->bool)))
              ((f:(A->bool)->real) (u:A->bool))))) =
    (f:(A->bool)->real) (s:A->bool) [35]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM SUM_LMUL]),4,3,34;
    ((((/\) :bool->bool->bool)
      ((((=) :real->real->bool)
        (((sum :((A->bool)->bool)->((A->bool)->real)->real)
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :((A->bool)->bool)->bool)
             (\(t :A->bool).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                 (v :A->bool))
                ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                 (s :A->bool))) (t :A->bool)))))))
         (\(t :A->bool).
          (((real_mul :real->real->real)
            (((real_pow :real->num->real)
              ((real_neg :real->real)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((CARD :(A->bool)->num) (t :A->bool))))
           ((g :(A->bool)->real) (t :A->bool))))))
       (((sum :((A->bool)->bool)->((A->bool)->real)->real)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :((A->bool)->bool)->bool)
            (\(t :A->bool).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                (v :A->bool))
               ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                (s :A->bool))) (t :A->bool)))))))
        (\(t :A->bool).
         (((real_mul :real->real->real)
           (((real_pow :real->num->real)
             ((real_neg :real->real)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((CARD :(A->bool)->num) (t :A->bool))))
          (((sum :((A->bool)->bool)->((A->bool)->real)->real)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :((A->bool)->bool)->bool)
               (\(u :A->bool).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                      (u :A->bool))
                     ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                      (\(v :A->bool).
                       (((?) :((A->bool)->bool)->bool)
                        (\(u :A->bool).
                         ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                            (v :A->bool))
                           ((((SUBSET) :(A->bool)->(A->bool)->bool)
                             (u :A->bool)) (s :A->bool))) (u :A->bool))))))))
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (u :A->bool)) (t :A->bool)))) (u :A->bool)))))))
           (\(u :A->bool).
            (((real_mul :real->real->real)
              (((real_pow :real->num->real)
                ((real_neg :real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((CARD :(A->bool)->num) (u :A->bool))))
             ((f :(A->bool)->real) (u :A->bool))))))))))
     ((((=) :real->real->bool)
       (((sum :((A->bool)->bool)->((A->bool)->real)->real)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :((A->bool)->bool)->bool)
            (\(t :A->bool).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                (v :A->bool))
               ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                (s :A->bool))) (t :A->bool)))))))
        (\(t :A->bool).
         (((real_mul :real->real->real)
           (((real_pow :real->num->real)
             ((real_neg :real->real)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((CARD :(A->bool)->num) (t :A->bool))))
          (((sum :((A->bool)->bool)->((A->bool)->real)->real)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :((A->bool)->bool)->bool)
               (\(u :A->bool).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :(A->bool)->((A->bool)->bool)->bool)
                      (u :A->bool))
                     ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                      (\(v :A->bool).
                       (((?) :((A->bool)->bool)->bool)
                        (\(u :A->bool).
                         ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                            (v :A->bool))
                           ((((SUBSET) :(A->bool)->(A->bool)->bool)
                             (u :A->bool)) (s :A->bool))) (u :A->bool))))))))
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (u :A->bool)) (t :A->bool)))) (u :A->bool)))))))
           (\(u :A->bool).
            (((real_mul :real->real->real)
              (((real_pow :real->num->real)
                ((real_neg :real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((CARD :(A->bool)->num) (u :A->bool))))
             ((f :(A->bool)->real) (u :A->bool)))))))))
      ((f :(A->bool)->real) (s :A->bool)))) [36]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,7,35;
    ?(y:real).
        (sum:((A->bool)->bool)->((A->bool)->real)->real)
        {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool)}
        (\(t:A->bool).
             (real_mul:real->real->real)
             ((real_pow:real->num->real)
              ((real_neg:real->real) ((real_of_num:num->real)1))
             ((CARD:(A->bool)->num) (t:A->bool)))
             ((g:(A->bool)->real) (t:A->bool))) =
        (y:real) /\
        (y:real) = (f:(A->bool)->real) (s:A->bool) [37]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC
  (parse_term
     "sum {t:A->bool | t SUBSET s}\n                  (\\t. (-- &1) pow (CARD t) *\n                       sum {u | u IN {u | u SUBSET s} /\\ u SUBSET t}\n                           (\\u. (-- &1) pow (CARD u) * f(u)))")),4,3,36;
    (sum:((A->bool)->bool)->((A->bool)->real)->real)
    {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool)}
    (\(t:A->bool).
         (real_mul:real->real->real)
         ((real_pow:real->num->real)
          ((real_neg:real->real) ((real_of_num:num->real)1))
         ((CARD:(A->bool)->num) (t:A->bool)))
         ((g:(A->bool)->real) (t:A->bool))) =
    (f:(A->bool)->real) (s:A->bool) [38]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC EQ_TRANS),4,3,37;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC SYM_CONV),4,3,38;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The more typical non-symmetric version.                                   *)
(* ------------------------------------------------------------------------- *)

let INCLUSION_EXCLUSION_MOBIUS = Miz3_inline.prove
 (`!f g:(A->bool)->real.
        (!s. FINITE s ==> g(s) = sum {t | t SUBSET s} f)
        ==> !s. FINITE s
                ==> f(s) = sum {t | t SUBSET s}
                               (\t. (-- &1) pow (CARD s - CARD t) * g(t))`,
  ("@binding:100/inclusion_exclusion.ml:355:4:INCLUSION_EXCLUSION_MOBIUS:0", {miz|(((!) :(((A->bool)->real)->bool)->bool)
 (\(f :(A->bool)->real).
  (((!) :(((A->bool)->real)->bool)->bool)
   (\(g :(A->bool)->real).
    ((((==>) :bool->bool->bool)
      (((!) :((A->bool)->bool)->bool)
       (\(s :A->bool).
        ((((==>) :bool->bool->bool)
          ((FINITE :(A->bool)->bool) (s :A->bool)))
         ((((=) :real->real->bool) ((g :(A->bool)->real) (s :A->bool)))
          (((sum :((A->bool)->bool)->((A->bool)->real)->real)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :((A->bool)->bool)->bool)
               (\(t :A->bool).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                    (t :A->bool)) (s :A->bool))) (t :A->bool)))))))
           (f :(A->bool)->real)))))))
     (((!) :((A->bool)->bool)->bool)
      (\(s :A->bool).
       ((((==>) :bool->bool->bool)
         ((FINITE :(A->bool)->bool) (s :A->bool)))
        ((((=) :real->real->bool) ((f :(A->bool)->real) (s :A->bool)))
         (((sum :((A->bool)->bool)->((A->bool)->real)->real)
           ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
            (\(v :A->bool).
             (((?) :((A->bool)->bool)->bool)
              (\(t :A->bool).
               ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                  (v :A->bool))
                 ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                  (s :A->bool))) (t :A->bool)))))))
          (\(t :A->bool).
           (((real_mul :real->real->real)
             (((real_pow :real->num->real)
               ((real_neg :real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((((-) :num->num->num)
                ((CARD :(A->bool)->num) (s :A->bool)))
               ((CARD :(A->bool)->num) (t :A->bool)))))
            ((g :(A->bool)->real) (t :A->bool)))))))))))))) [1]
proof
  (((!) :(((A->bool)->real)->bool)->bool)
   (\(f :(A->bool)->real).
    (((!) :(((A->bool)->real)->bool)->bool)
     (\(g :(A->bool)->real).
      (((!) :((A->bool)->bool)->bool)
       (\(s :A->bool).
        ((((==>) :bool->bool->bool)
          ((FINITE :(A->bool)->bool) (s :A->bool)))
         ((((==>) :bool->bool->bool)
           (((!) :((A->bool)->bool)->bool)
            (\(s :A->bool).
             ((((==>) :bool->bool->bool)
               ((FINITE :(A->bool)->bool) (s :A->bool)))
              ((((=) :real->real->bool)
                ((g :(A->bool)->real) (s :A->bool)))
               (((sum :((A->bool)->bool)->((A->bool)->real)->real)
                 ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
                  (\(v :A->bool).
                   (((?) :((A->bool)->bool)->bool)
                    (\(t :A->bool).
                     ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                        (v :A->bool))
                       ((((SUBSET) :(A->bool)->(A->bool)->bool)
                         (t :A->bool)) (s :A->bool))) (t :A->bool)))))))
                (f :(A->bool)->real)))))))
          ((((=) :real->real->bool)
            ((f :(A->bool)->real) (s :A->bool)))
           (((sum :((A->bool)->bool)->((A->bool)->real)->real)
             ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
              (\(v :A->bool).
               (((?) :((A->bool)->bool)->bool)
                (\(t :A->bool).
                 ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                    (v :A->bool))
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (t :A->bool)) (s :A->bool))) (t :A->bool)))))))
            (\(t :A->bool).
             (((real_mul :real->real->real)
               (((real_pow :real->num->real)
                 ((real_neg :real->real)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((((-) :num->num->num)
                  ((CARD :(A->bool)->num) (s :A->bool)))
                 ((CARD :(A->bool)->num) (t :A->bool)))))
              ((g :(A->bool)->real) (t :A->bool)))))))))))))) [2]
  proof
    let f g be (A->bool)->real;
    let s be A->bool;
    assume (FINITE:(A->bool)->bool) (s:A->bool) [3];
    assume !(s:A->bool).
               (FINITE:(A->bool)->bool) (s:A->bool)
               ==> (g:(A->bool)->real) (s:A->bool) =
                   (sum:((A->bool)->bool)->((A->bool)->real)->real)
                   {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool)}
                   (f:(A->bool)->real) [4];
    !(s:A->bool).
        (FINITE:(A->bool)->bool) (s:A->bool)
        ==> (g:(A->bool)->real) (s:A->bool) =
            (sum:((A->bool)->bool)->((A->bool)->real)->real)
            {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool)}
            (\(t:A->bool).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 ((CARD:(A->bool)->num) (t:A->bool) +
                  (CARD:(A->bool)->num) (t:A->bool)))
                 ((f:(A->bool)->real) (t:A->bool))) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [EVEN_ADD; REAL_POW_ONE; REAL_POW_NEG; REAL_MUL_LID; ETA_AX]),4,3;
    !(u:A->bool).
        (u:A->bool) IN {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool)}
        ==> (\(x:A->bool).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 ((CARD:(A->bool)->num) (s:A->bool)))
                 ((real_mul:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_neg:real->real) ((real_of_num:num->real)1))
                  ((CARD:(A->bool)->num) (x:A->bool)))
                 ((g:(A->bool)->real) (x:A->bool))))
            (u:A->bool) =
            (\(t:A->bool).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 ((CARD:(A->bool)->num) (s:A->bool) -
                  (CARD:(A->bool)->num) (t:A->bool)))
                 ((g:(A->bool)->real) (t:A->bool)))
            (u:A->bool) [6]
    proof
      let u be A->bool;
      (EVEN:num->bool) ((CARD:(A->bool)->num) (u:A->bool))
      ==> (EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool))
      ==> (u:A->bool) SUBSET (s:A->bool)
      ==> (real_mul:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)1))
          ((g:(A->bool)->real) (u:A->bool)) =
          (real_mul:real->real->real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_of_num:num->real)1))
          ((g:(A->bool)->real) (u:A->bool)) [7]
      proof
        assume (EVEN:num->bool) ((CARD:(A->bool)->num) (u:A->bool)) [8];
        assume (EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool)) [9];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),4,3,9,8;
      ~(EVEN:num->bool) ((CARD:(A->bool)->num) (u:A->bool))
      ==> (EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool))
      ==> (u:A->bool) SUBSET (s:A->bool)
      ==> (real_mul:real->real->real)
          ((real_mul:real->real->real) ((real_of_num:num->real)1)
          ((real_neg:real->real) ((real_of_num:num->real)1)))
          ((g:(A->bool)->real) (u:A->bool)) =
          (real_mul:real->real->real)
          ((real_div:real->real->real) ((real_of_num:num->real)1)
          ((real_neg:real->real) ((real_of_num:num->real)1)))
          ((g:(A->bool)->real) (u:A->bool)) [10]
      proof
        assume ~(EVEN:num->bool) ((CARD:(A->bool)->num) (u:A->bool)) [11];
        assume (EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool)) [12];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),4,3,12,11;
      (EVEN:num->bool) ((CARD:(A->bool)->num) (u:A->bool))
      ==> ~(EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool))
      ==> (u:A->bool) SUBSET (s:A->bool)
      ==> (real_mul:real->real->real)
          ((real_mul:real->real->real)
           ((real_neg:real->real) ((real_of_num:num->real)1))
          ((real_of_num:num->real)1))
          ((g:(A->bool)->real) (u:A->bool)) =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_neg:real->real) ((real_of_num:num->real)1))
          ((real_of_num:num->real)1))
          ((g:(A->bool)->real) (u:A->bool)) [13]
      proof
        assume (EVEN:num->bool) ((CARD:(A->bool)->num) (u:A->bool)) [14];
        assume ~(EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool)) [15];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),4,3,15,14;
      ~(EVEN:num->bool) ((CARD:(A->bool)->num) (u:A->bool))
      ==> ~(EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool))
      ==> (u:A->bool) SUBSET (s:A->bool)
      ==> (real_mul:real->real->real)
          ((real_mul:real->real->real)
           ((real_neg:real->real) ((real_of_num:num->real)1))
          ((real_neg:real->real) ((real_of_num:num->real)1)))
          ((g:(A->bool)->real) (u:A->bool)) =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_neg:real->real) ((real_of_num:num->real)1))
          ((real_neg:real->real) ((real_of_num:num->real)1)))
          ((g:(A->bool)->real) (u:A->bool)) [16]
      proof
        assume ~(EVEN:num->bool) ((CARD:(A->bool)->num) (u:A->bool)) [17];
        assume ~(EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool)) [18];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),4,3,18,17;
      (u:A->bool) SUBSET (s:A->bool)
      ==> (real_mul:real->real->real)
          ((real_mul:real->real->real)
           (if (EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool))
            then (real_of_num:num->real)1
            else (real_neg:real->real) ((real_of_num:num->real)1))
          (if (EVEN:num->bool) ((CARD:(A->bool)->num) (u:A->bool))
           then (real_of_num:num->real)1
           else (real_neg:real->real) ((real_of_num:num->real)1)))
          ((g:(A->bool)->real) (u:A->bool)) =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           (if (EVEN:num->bool) ((CARD:(A->bool)->num) (s:A->bool))
            then (real_of_num:num->real)1
            else (real_neg:real->real) ((real_of_num:num->real)1))
          (if (EVEN:num->bool) ((CARD:(A->bool)->num) (u:A->bool))
           then (real_of_num:num->real)1
           else (real_neg:real->real) ((real_of_num:num->real)1)))
          ((g:(A->bool)->real) (u:A->bool)) [19]
        by MIZ3_HOL_BRANCHES [""; ""] 4 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),4,3,7,10,13,16;
      (u:A->bool) SUBSET (s:A->bool)
      ==> (real_mul:real->real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
           ((CARD:(A->bool)->num) (s:A->bool)))
          ((real_pow:real->num->real)
           ((real_neg:real->real) ((real_of_num:num->real)1))
          ((CARD:(A->bool)->num) (u:A->bool))))
          ((g:(A->bool)->real) (u:A->bool)) =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
           ((CARD:(A->bool)->num) (s:A->bool)))
          ((real_pow:real->num->real)
           ((real_neg:real->real) ((real_of_num:num->real)1))
          ((CARD:(A->bool)->num) (u:A->bool))))
          ((g:(A->bool)->real) (u:A->bool)) [20]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_POW_NEG; REAL_POW_ONE]),4,3,19;
      (u:A->bool) SUBSET (s:A->bool)
      ==> (real_mul:real->real->real)
          ((real_mul:real->real->real)
           ((real_pow:real->num->real)
            ((real_neg:real->real) ((real_of_num:num->real)1))
           ((CARD:(A->bool)->num) (s:A->bool)))
          ((real_pow:real->num->real)
           ((real_neg:real->real) ((real_of_num:num->real)1))
          ((CARD:(A->bool)->num) (u:A->bool))))
          ((g:(A->bool)->real) (u:A->bool)) =
          (real_mul:real->real->real)
          ((real_pow:real->num->real)
           ((real_neg:real->real) ((real_of_num:num->real)1))
          ((CARD:(A->bool)->num) (s:A->bool) -
           (CARD:(A->bool)->num) (u:A->bool)))
          ((g:(A->bool)->real) (u:A->bool)) [21]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [REAL_POW_SUB; REAL_ARITH (parse_term "~(-- &1 = &0)"); CARD_SUBSET]),4,3,20;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IN_ELIM_THM; REAL_MUL_ASSOC])),4,3,21;
    !(x:A->bool).
        (x:A->bool) IN {(t:A->bool) | (t:A->bool) SUBSET (s:A->bool)}
        ==> (\(x:A->bool).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 ((CARD:(A->bool)->num) (s:A->bool)))
                 ((real_mul:real->real->real)
                  ((real_pow:real->num->real)
                   ((real_neg:real->real) ((real_of_num:num->real)1))
                  ((CARD:(A->bool)->num) (x:A->bool)))
                 ((g:(A->bool)->real) (x:A->bool))))
            (x:A->bool) =
            (\(t:A->bool).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real)
                  ((real_neg:real->real) ((real_of_num:num->real)1))
                 ((CARD:(A->bool)->num) (s:A->bool) -
                  (CARD:(A->bool)->num) (t:A->bool)))
                 ((g:(A->bool)->real) (t:A->bool)))
            (x:A->bool) [22]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "u:A->bool"))),4,3,6;
    ((((=) :real->real->bool)
    (((sum :((A->bool)->bool)->((A->bool)->real)->real)
    ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
     (\(v :A->bool).
      (((?) :((A->bool)->bool)->bool)
       (\(t :A->bool).
        ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
          ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
           (s :A->bool))) (t :A->bool)))))))
    (\(x :A->bool).
    (((real_mul :real->real->real)
      (((real_pow :real->num->real)
        ((real_neg :real->real)
         ((real_of_num :num->real)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((CARD :(A->bool)->num) (s :A->bool))))
     (((real_mul :real->real->real)
       (((real_pow :real->num->real)
         ((real_neg :real->real)
          ((real_of_num :num->real)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((CARD :(A->bool)->num) (x :A->bool))))
      ((g :(A->bool)->real) (x :A->bool)))))))
    (((sum :((A->bool)->bool)->((A->bool)->real)->real)
    ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
    (\(v :A->bool).
     (((?) :((A->bool)->bool)->bool)
      (\(t :A->bool).
       ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
         ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
          (s :A->bool))) (t :A->bool)))))))
    (\(t :A->bool).
    (((real_mul :real->real->real)
     (((real_pow :real->num->real)
       ((real_neg :real->real)
        ((real_of_num :num->real)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
      ((((-) :num->num->num) ((CARD :(A->bool)->num) (s :A->bool)))
       ((CARD :(A->bool)->num) (t :A->bool)))))
    ((g :(A->bool)->real) (t :A->bool)))))) [23]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC SUM_EQ),4,3,22;
    ((((=) :real->real->bool)
      (((real_mul :real->real->real)
        (((real_pow :real->num->real)
          ((real_neg :real->real)
           ((real_of_num :num->real)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         ((CARD :(A->bool)->num) (s :A->bool))))
       (((sum :((A->bool)->bool)->((A->bool)->real)->real)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :((A->bool)->bool)->bool)
            (\(t :A->bool).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                (v :A->bool))
               ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                (s :A->bool))) (t :A->bool)))))))
        (\(t :A->bool).
         (((real_mul :real->real->real)
           (((real_pow :real->num->real)
             ((real_neg :real->real)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((CARD :(A->bool)->num) (t :A->bool))))
          ((g :(A->bool)->real) (t :A->bool)))))))
     (((sum :((A->bool)->bool)->((A->bool)->real)->real)
       ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
        (\(v :A->bool).
         (((?) :((A->bool)->bool)->bool)
          (\(t :A->bool).
           ((((SETSPEC :(A->bool)->bool->(A->bool)->bool) (v :A->bool))
             ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
              (s :A->bool))) (t :A->bool)))))))
      (\(t :A->bool).
       (((real_mul :real->real->real)
         (((real_pow :real->num->real)
           ((real_neg :real->real)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((((-) :num->num->num) ((CARD :(A->bool)->num) (s :A->bool)))
           ((CARD :(A->bool)->num) (t :A->bool)))))
        ((g :(A->bool)->real) (t :A->bool)))))) [24]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM SUM_LMUL]),4,3,23;
    ((((==>) :bool->bool->bool)
      ((((=) :real->real->bool) ((f :(A->bool)->real) (s :A->bool)))
       (((real_mul :real->real->real)
         (((real_pow :real->num->real)
           ((real_neg :real->real)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((CARD :(A->bool)->num) (s :A->bool))))
        (((sum :((A->bool)->bool)->((A->bool)->real)->real)
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :((A->bool)->bool)->bool)
             (\(t :A->bool).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                 (v :A->bool))
                ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                 (s :A->bool))) (t :A->bool)))))))
         (\(t :A->bool).
          (((real_mul :real->real->real)
            (((real_pow :real->num->real)
              ((real_neg :real->real)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((CARD :(A->bool)->num) (t :A->bool))))
           ((g :(A->bool)->real) (t :A->bool))))))))
     ((((=) :real->real->bool) ((f :(A->bool)->real) (s :A->bool)))
      (((sum :((A->bool)->bool)->((A->bool)->real)->real)
        ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
         (\(v :A->bool).
          (((?) :((A->bool)->bool)->bool)
           (\(t :A->bool).
            ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
               (v :A->bool))
              ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
               (s :A->bool))) (t :A->bool)))))))
       (\(t :A->bool).
        (((real_mul :real->real->real)
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((-) :num->num->num)
             ((CARD :(A->bool)->num) (s :A->bool)))
            ((CARD :(A->bool)->num) (t :A->bool)))))
         ((g :(A->bool)->real) (t :A->bool))))))) [25]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN SUBST1_TAC),4,3,24;
    ((((==>) :bool->bool->bool)
      ((((=) :real->real->bool)
        (((real_mul :real->real->real)
          (((real_pow :real->num->real)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
           ((CARD :(A->bool)->num) (s :A->bool))))
         ((f :(A->bool)->real) (s :A->bool))))
       (((real_mul :real->real->real)
         (((real_pow :real->num->real)
           ((real_neg :real->real)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((CARD :(A->bool)->num) (s :A->bool))))
        (((sum :((A->bool)->bool)->((A->bool)->real)->real)
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :((A->bool)->bool)->bool)
             (\(t :A->bool).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                 (v :A->bool))
                ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                 (s :A->bool))) (t :A->bool)))))))
         (\(t :A->bool).
          (((real_mul :real->real->real)
            (((real_pow :real->num->real)
              ((real_neg :real->real)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((CARD :(A->bool)->num) (t :A->bool))))
           ((g :(A->bool)->real) (t :A->bool))))))))
     ((((=) :real->real->bool) ((f :(A->bool)->real) (s :A->bool)))
      (((sum :((A->bool)->bool)->((A->bool)->real)->real)
        ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
         (\(v :A->bool).
          (((?) :((A->bool)->bool)->bool)
           (\(t :A->bool).
            ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
               (v :A->bool))
              ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
               (s :A->bool))) (t :A->bool)))))))
       (\(t :A->bool).
        (((real_mul :real->real->real)
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((-) :num->num->num)
             ((CARD :(A->bool)->num) (s :A->bool)))
            ((CARD :(A->bool)->num) (t :A->bool)))))
         ((g :(A->bool)->real) (t :A->bool))))))) [26]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_POW_ONE; REAL_MUL_LID]),4,3,25;
    ((((==>) :bool->bool->bool)
      ((((=) :real->real->bool)
        (((real_mul :real->real->real)
          (((real_pow :real->num->real)
            (((real_pow :real->num->real)
              ((real_neg :real->real)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((NUMERAL :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((CARD :(A->bool)->num) (s :A->bool))))
         ((f :(A->bool)->real) (s :A->bool))))
       (((real_mul :real->real->real)
         (((real_pow :real->num->real)
           ((real_neg :real->real)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((CARD :(A->bool)->num) (s :A->bool))))
        (((sum :((A->bool)->bool)->((A->bool)->real)->real)
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :((A->bool)->bool)->bool)
             (\(t :A->bool).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                 (v :A->bool))
                ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                 (s :A->bool))) (t :A->bool)))))))
         (\(t :A->bool).
          (((real_mul :real->real->real)
            (((real_pow :real->num->real)
              ((real_neg :real->real)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((CARD :(A->bool)->num) (t :A->bool))))
           ((g :(A->bool)->real) (t :A->bool))))))))
     ((((=) :real->real->bool) ((f :(A->bool)->real) (s :A->bool)))
      (((sum :((A->bool)->bool)->((A->bool)->real)->real)
        ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
         (\(v :A->bool).
          (((?) :((A->bool)->bool)->bool)
           (\(t :A->bool).
            ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
               (v :A->bool))
              ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
               (s :A->bool))) (t :A->bool)))))))
       (\(t :A->bool).
        (((real_mul :real->real->real)
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((-) :num->num->num)
             ((CARD :(A->bool)->num) (s :A->bool)))
            ((CARD :(A->bool)->num) (t :A->bool)))))
         ((g :(A->bool)->real) (t :A->bool))))))) [27]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC REAL_RAT_REDUCE_CONV),4,3,26;
    ((((==>) :bool->bool->bool)
      ((((=) :real->real->bool)
        (((real_mul :real->real->real)
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((*) :num->num->num)
             ((NUMERAL :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
            ((CARD :(A->bool)->num) (s :A->bool)))))
         ((f :(A->bool)->real) (s :A->bool))))
       (((real_mul :real->real->real)
         (((real_pow :real->num->real)
           ((real_neg :real->real)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((CARD :(A->bool)->num) (s :A->bool))))
        (((sum :((A->bool)->bool)->((A->bool)->real)->real)
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :((A->bool)->bool)->bool)
             (\(t :A->bool).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                 (v :A->bool))
                ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                 (s :A->bool))) (t :A->bool)))))))
         (\(t :A->bool).
          (((real_mul :real->real->real)
            (((real_pow :real->num->real)
              ((real_neg :real->real)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((CARD :(A->bool)->num) (t :A->bool))))
           ((g :(A->bool)->real) (t :A->bool))))))))
     ((((=) :real->real->bool) ((f :(A->bool)->real) (s :A->bool)))
      (((sum :((A->bool)->bool)->((A->bool)->real)->real)
        ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
         (\(v :A->bool).
          (((?) :((A->bool)->bool)->bool)
           (\(t :A->bool).
            ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
               (v :A->bool))
              ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
               (s :A->bool))) (t :A->bool)))))))
       (\(t :A->bool).
        (((real_mul :real->real->real)
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((-) :num->num->num)
             ((CARD :(A->bool)->num) (s :A->bool)))
            ((CARD :(A->bool)->num) (t :A->bool)))))
         ((g :(A->bool)->real) (t :A->bool))))))) [28]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM REAL_POW_POW]),4,3,27;
    ((((==>) :bool->bool->bool)
      ((((=) :real->real->bool)
        (((real_mul :real->real->real)
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((CARD :(A->bool)->num) (s :A->bool))))
         (((real_mul :real->real->real)
           (((real_pow :real->num->real)
             ((real_neg :real->real)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((CARD :(A->bool)->num) (s :A->bool))))
          ((f :(A->bool)->real) (s :A->bool)))))
       (((real_mul :real->real->real)
         (((real_pow :real->num->real)
           ((real_neg :real->real)
            ((real_of_num :num->real)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
          ((CARD :(A->bool)->num) (s :A->bool))))
        (((sum :((A->bool)->bool)->((A->bool)->real)->real)
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :((A->bool)->bool)->bool)
             (\(t :A->bool).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                 (v :A->bool))
                ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                 (s :A->bool))) (t :A->bool)))))))
         (\(t :A->bool).
          (((real_mul :real->real->real)
            (((real_pow :real->num->real)
              ((real_neg :real->real)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((CARD :(A->bool)->num) (t :A->bool))))
           ((g :(A->bool)->real) (t :A->bool))))))))
     ((((=) :real->real->bool) ((f :(A->bool)->real) (s :A->bool)))
      (((sum :((A->bool)->bool)->((A->bool)->real)->real)
        ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
         (\(v :A->bool).
          (((?) :((A->bool)->bool)->bool)
           (\(t :A->bool).
            ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
               (v :A->bool))
              ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
               (s :A->bool))) (t :A->bool)))))))
       (\(t :A->bool).
        (((real_mul :real->real->real)
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((-) :num->num->num)
             ((CARD :(A->bool)->num) (s :A->bool)))
            ((CARD :(A->bool)->num) (t :A->bool)))))
         ((g :(A->bool)->real) (t :A->bool))))))) [29]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_MUL_ASSOC; GSYM REAL_POW_ADD; GSYM MULT_2]),4,3,28;
    ((((==>) :bool->bool->bool)
      ((((=) :real->real->bool)
        (((real_mul :real->real->real)
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((CARD :(A->bool)->num) (s :A->bool))))
         ((f :(A->bool)->real) (s :A->bool))))
       (((sum :((A->bool)->bool)->((A->bool)->real)->real)
         ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
          (\(v :A->bool).
           (((?) :((A->bool)->bool)->bool)
            (\(t :A->bool).
             ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                (v :A->bool))
               ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                (s :A->bool))) (t :A->bool)))))))
        (\(t :A->bool).
         (((real_mul :real->real->real)
           (((real_pow :real->num->real)
             ((real_neg :real->real)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((CARD :(A->bool)->num) (t :A->bool))))
          ((g :(A->bool)->real) (t :A->bool)))))))
     ((((=) :real->real->bool) ((f :(A->bool)->real) (s :A->bool)))
      (((sum :((A->bool)->bool)->((A->bool)->real)->real)
        ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
         (\(v :A->bool).
          (((?) :((A->bool)->bool)->bool)
           (\(t :A->bool).
            ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
               (v :A->bool))
              ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
               (s :A->bool))) (t :A->bool)))))))
       (\(t :A->bool).
        (((real_mul :real->real->real)
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((-) :num->num->num)
             ((CARD :(A->bool)->num) (s :A->bool)))
            ((CARD :(A->bool)->num) (t :A->bool)))))
         ((g :(A->bool)->real) (t :A->bool))))))) [30]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN
  ((o) MP_TAC (AP_TERM (parse_term "(*) ((-- &1) pow (CARD(s:A->bool)))")))),4,3,29;
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        ((FINITE :(A->bool)->bool) (s :A->bool)))
       ((((=) :real->real->bool)
         (((real_mul :real->real->real)
           (((real_pow :real->num->real)
             ((real_neg :real->real)
              ((real_of_num :num->real)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            ((CARD :(A->bool)->num) (s :A->bool))))
          ((f :(A->bool)->real) (s :A->bool))))
        (((sum :((A->bool)->bool)->((A->bool)->real)->real)
          ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
           (\(v :A->bool).
            (((?) :((A->bool)->bool)->bool)
             (\(t :A->bool).
              ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                 (v :A->bool))
                ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
                 (s :A->bool))) (t :A->bool)))))))
         (\(t :A->bool).
          (((real_mul :real->real->real)
            (((real_pow :real->num->real)
              ((real_neg :real->real)
               ((real_of_num :num->real)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             ((CARD :(A->bool)->num) (t :A->bool))))
           ((g :(A->bool)->real) (t :A->bool))))))))
     ((((=) :real->real->bool) ((f :(A->bool)->real) (s :A->bool)))
      (((sum :((A->bool)->bool)->((A->bool)->real)->real)
        ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
         (\(v :A->bool).
          (((?) :((A->bool)->bool)->bool)
           (\(t :A->bool).
            ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
               (v :A->bool))
              ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
               (s :A->bool))) (t :A->bool)))))))
       (\(t :A->bool).
        (((real_mul :real->real->real)
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((-) :num->num->num)
             ((CARD :(A->bool)->num) (s :A->bool)))
            ((CARD :(A->bool)->num) (t :A->bool)))))
         ((g :(A->bool)->real) (t :A->bool))))))) [31]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,3,30;
    ((((==>) :bool->bool->bool)
      (((!) :((A->bool)->bool)->bool)
       (\(s :A->bool).
        ((((==>) :bool->bool->bool)
          ((FINITE :(A->bool)->bool) (s :A->bool)))
         ((((=) :real->real->bool)
           (((real_mul :real->real->real)
             (((real_pow :real->num->real)
               ((real_neg :real->real)
                ((real_of_num :num->real)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              ((CARD :(A->bool)->num) (s :A->bool))))
            ((f :(A->bool)->real) (s :A->bool))))
          (((sum :((A->bool)->bool)->((A->bool)->real)->real)
            ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
             (\(v :A->bool).
              (((?) :((A->bool)->bool)->bool)
               (\(t :A->bool).
                ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                   (v :A->bool))
                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                    (t :A->bool)) (s :A->bool))) (t :A->bool)))))))
           (\(t :A->bool).
            (((real_mul :real->real->real)
              (((real_pow :real->num->real)
                ((real_neg :real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((CARD :(A->bool)->num) (t :A->bool))))
             ((g :(A->bool)->real) (t :A->bool))))))))))
     ((((=) :real->real->bool) ((f :(A->bool)->real) (s :A->bool)))
      (((sum :((A->bool)->bool)->((A->bool)->real)->real)
        ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
         (\(v :A->bool).
          (((?) :((A->bool)->bool)->bool)
           (\(t :A->bool).
            ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
               (v :A->bool))
              ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
               (s :A->bool))) (t :A->bool)))))))
       (\(t :A->bool).
        (((real_mul :real->real->real)
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((-) :num->num->num)
             ((CARD :(A->bool)->num) (s :A->bool)))
            ((CARD :(A->bool)->num) (t :A->bool)))))
         ((g :(A->bool)->real) (t :A->bool))))))) [32]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "s:A->bool")))),4,3,31;
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        (((!) :((A->bool)->bool)->bool)
         (\(s :A->bool).
          ((((==>) :bool->bool->bool)
            ((FINITE :(A->bool)->bool) (s :A->bool)))
           ((((=) :real->real->bool)
             ((g :(A->bool)->real) (s :A->bool)))
            (((sum :((A->bool)->bool)->((A->bool)->real)->real)
              ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
               (\(v :A->bool).
                (((?) :((A->bool)->bool)->bool)
                 (\(t :A->bool).
                  ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                     (v :A->bool))
                    ((((SUBSET) :(A->bool)->(A->bool)->bool)
                      (t :A->bool)) (s :A->bool))) (t :A->bool)))))))
             (\(t :A->bool).
              (((real_mul :real->real->real)
                (((real_pow :real->num->real)
                  ((real_neg :real->real)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((+) :num->num->num)
                   ((CARD :(A->bool)->num) (t :A->bool)))
                  ((CARD :(A->bool)->num) (t :A->bool)))))
               ((f :(A->bool)->real) (t :A->bool))))))))))
       (((!) :((A->bool)->bool)->bool)
        (\(s :A->bool).
         ((((==>) :bool->bool->bool)
           ((FINITE :(A->bool)->bool) (s :A->bool)))
          ((((=) :real->real->bool)
            (((real_mul :real->real->real)
              (((real_pow :real->num->real)
                ((real_neg :real->real)
                 ((real_of_num :num->real)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((CARD :(A->bool)->num) (s :A->bool))))
             ((f :(A->bool)->real) (s :A->bool))))
           (((sum :((A->bool)->bool)->((A->bool)->real)->real)
             ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
              (\(v :A->bool).
               (((?) :((A->bool)->bool)->bool)
                (\(t :A->bool).
                 ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                    (v :A->bool))
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (t :A->bool)) (s :A->bool))) (t :A->bool)))))))
            (\(t :A->bool).
             (((real_mul :real->real->real)
               (((real_pow :real->num->real)
                 ((real_neg :real->real)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((CARD :(A->bool)->num) (t :A->bool))))
              ((g :(A->bool)->real) (t :A->bool)))))))))))
     ((((=) :real->real->bool) ((f :(A->bool)->real) (s :A->bool)))
      (((sum :((A->bool)->bool)->((A->bool)->real)->real)
        ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
         (\(v :A->bool).
          (((?) :((A->bool)->bool)->bool)
           (\(t :A->bool).
            ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
               (v :A->bool))
              ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
               (s :A->bool))) (t :A->bool)))))))
       (\(t :A->bool).
        (((real_mul :real->real->real)
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((-) :num->num->num)
             ((CARD :(A->bool)->num) (s :A->bool)))
            ((CARD :(A->bool)->num) (t :A->bool)))))
         ((g :(A->bool)->real) (t :A->bool))))))) [33]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),4,3,5,32;
    ((((==>) :bool->bool->bool)
      ((((==>) :bool->bool->bool)
        (((!) :((A->bool)->bool)->bool)
         (\(s :A->bool).
          ((((==>) :bool->bool->bool)
            ((FINITE :(A->bool)->bool) (s :A->bool)))
           ((((=) :real->real->bool)
             ((g :(A->bool)->real) (s :A->bool)))
            (((sum :((A->bool)->bool)->((A->bool)->real)->real)
              ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
               (\(v :A->bool).
                (((?) :((A->bool)->bool)->bool)
                 (\(t :A->bool).
                  ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                     (v :A->bool))
                    ((((SUBSET) :(A->bool)->(A->bool)->bool)
                      (t :A->bool)) (s :A->bool))) (t :A->bool)))))))
             (\(t :A->bool).
              (((real_mul :real->real->real)
                (((real_pow :real->num->real)
                  ((real_neg :real->real)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((CARD :(A->bool)->num) (t :A->bool))))
               ((\(t :A->bool).
                 (((real_mul :real->real->real)
                   (((real_pow :real->num->real)
                     ((real_neg :real->real)
                      ((real_of_num :num->real)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    ((CARD :(A->bool)->num) (t :A->bool))))
                  ((f :(A->bool)->real) (t :A->bool)))) (t :A->bool))))))))))
       (((!) :((A->bool)->bool)->bool)
        (\(s :A->bool).
         ((((==>) :bool->bool->bool)
           ((FINITE :(A->bool)->bool) (s :A->bool)))
          ((((=) :real->real->bool)
            ((\(t :A->bool).
              (((real_mul :real->real->real)
                (((real_pow :real->num->real)
                  ((real_neg :real->real)
                   ((real_of_num :num->real)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((CARD :(A->bool)->num) (t :A->bool))))
               ((f :(A->bool)->real) (t :A->bool)))) (s :A->bool)))
           (((sum :((A->bool)->bool)->((A->bool)->real)->real)
             ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
              (\(v :A->bool).
               (((?) :((A->bool)->bool)->bool)
                (\(t :A->bool).
                 ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
                    (v :A->bool))
                   ((((SUBSET) :(A->bool)->(A->bool)->bool)
                     (t :A->bool)) (s :A->bool))) (t :A->bool)))))))
            (\(t :A->bool).
             (((real_mul :real->real->real)
               (((real_pow :real->num->real)
                 ((real_neg :real->real)
                  ((real_of_num :num->real)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((CARD :(A->bool)->num) (t :A->bool))))
              ((g :(A->bool)->real) (t :A->bool)))))))))))
     ((((=) :real->real->bool) ((f :(A->bool)->real) (s :A->bool)))
      (((sum :((A->bool)->bool)->((A->bool)->real)->real)
        ((GSPEC :((A->bool)->bool)->(A->bool)->bool)
         (\(v :A->bool).
          (((?) :((A->bool)->bool)->bool)
           (\(t :A->bool).
            ((((SETSPEC :(A->bool)->bool->(A->bool)->bool)
               (v :A->bool))
              ((((SUBSET) :(A->bool)->(A->bool)->bool) (t :A->bool))
               (s :A->bool))) (t :A->bool)))))))
       (\(t :A->bool).
        (((real_mul :real->real->real)
          (((real_pow :real->num->real)
            ((real_neg :real->real)
             ((real_of_num :num->real)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
           ((((-) :num->num->num)
             ((CARD :(A->bool)->num) (s :A->bool)))
            ((CARD :(A->bool)->num) (t :A->bool)))))
         ((g :(A->bool)->real) (t :A->bool))))))) [34]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [REAL_MUL_ASSOC; GSYM REAL_POW_ADD])),4,3,33;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\t. -- &1 pow CARD(t:A->bool) * f t";
     parse_term "g:(A->bool)->real"] INCLUSION_EXCLUSION_SYMMETRIC)),4,3,34;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A related principle for real functions.                                   *)
(* ------------------------------------------------------------------------- *)

(*** Not clear how useful this is

needs "Library/products.ml";;

let INCLUSION_EXCLUSION_REAL_FUNCTION = prove
 (`!f s:A->bool.
        FINITE s
        ==> product s (\x. &1 - f x) =
            sum {t | t SUBSET s} (\t. (-- &1) pow (CARD t) * product t f)`,
  let lemma = prove
   (`{t | ?u. u SUBSET s /\ t = x INSERT u} =
     IMAGE (\s. x INSERT s) {t | t SUBSET s}`,
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    MESON_TAC[]) in
  GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[PRODUCT_CLAUSES; SUBSET_EMPTY; SUM_SING; CARD_CLAUSES; real_pow;
           SET_RULE `{x | x = a} = {a}`; REAL_MUL_RID] THEN
  REWRITE_TAC[SUBSET_INSERT_EXISTS] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `s:A->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[SET_RULE `{t | p t \/ q t} = {t | p t} UNION {t | q t}`] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_POWERSET; lemma; FINITE_IMAGE] THEN
    REWRITE_TAC[GSYM lemma] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM SUM_LMUL; REAL_SUB_RDISTRIB; REAL_MUL_LID; real_sub] THEN
  AP_TERM_TAC THEN REWRITE_TAC[lemma] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM SUM_NEG] THEN MATCH_MP_TAC SUM_EQ THEN
  SIMP_TAC[o_THM; IN_ELIM_THM] THEN X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(t:A->bool) /\ ~(x IN t)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET; FINITE_SUBSET]; ALL_TAC] THEN
  ASM_SIMP_TAC[PRODUCT_CLAUSES; CARD_CLAUSES; real_pow] THEN REAL_ARITH_TAC);;

***)

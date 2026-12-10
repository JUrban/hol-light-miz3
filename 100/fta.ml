(* ========================================================================= *)
(* The fundamental theorem of arithmetic (unique prime factorization).       *)
(* ========================================================================= *)

needs "Library/prime.ml";;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Definition of iterated product.                                           *)
(* ------------------------------------------------------------------------- *)

let nproduct = new_definition `nproduct = iterate ( * )`;;

let NPRODUCT_CLAUSES = Miz3_inline.prove
 (`(!f. nproduct {} f = 1) /\
   (!x f s. FINITE(s)
            ==> (nproduct (x INSERT s) f =
                 if x IN s then nproduct s f else f(x) * nproduct s f))`,
  ("@binding:100/fta.ml:15:4:NPRODUCT_CLAUSES:0", {miz|(!(f:?156922->num).
     (nproduct:(?156922->bool)->(?156922->num)->num) {}
     (f:?156922->num) =
     1) /\
(!(x:?156961) (f:?156961->num) (s:?156961->bool).
     (FINITE:(?156961->bool)->bool) (s:?156961->bool)
     ==> (nproduct:(?156961->bool)->(?156961->num)->num)
         ((x:?156961) INSERT (s:?156961->bool))
         (f:?156961->num) =
         (if (x:?156961) IN (s:?156961->bool)
          then (nproduct:(?156961->bool)->(?156961->num)->num)
               (s:?156961->bool)
               (f:?156961->num)
          else (f:?156961->num) (x:?156961) *
               (nproduct:(?156961->bool)->(?156961->num)->num)
               (s:?156961->bool)
               (f:?156961->num))) [1]
proof
  (monoidal:(num->num->num)->bool) ((*):num->num->num) [2]
    by REWRITE_TAC [MONOIDAL_MUL];
  (!(f:?156922->num).
       (iterate:(num->num->num)->(?156922->bool)->(?156922->num)->num)
       ((*):num->num->num)
       {}
       (f:?156922->num) =
       (neutral:(num->num->num)->num) ((*):num->num->num)) /\
  (!(f:?156961->num) (x:?156961) (s:?156961->bool).
       (FINITE:(?156961->bool)->bool) (s:?156961->bool)
       ==> (iterate:(num->num->num)->(?156961->bool)->(?156961->num)->num)
           ((*):num->num->num)
           ((x:?156961) INSERT (s:?156961->bool))
           (f:?156961->num) =
           (if (x:?156961) IN (s:?156961->bool)
            then (iterate:(num->num->num)->(?156961->bool)->(?156961->num)->num)
                 ((*):num->num->num)
                 (s:?156961->bool)
                 (f:?156961->num)
            else (f:?156961->num) (x:?156961) *
                 (iterate:(num->num->num)->(?156961->bool)->(?156961->num)->num)
                 ((*):num->num->num)
                 (s:?156961->bool)
                 (f:?156961->num))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC ITERATE_CLAUSES),2;
  (!(f:?156922->num).
       (iterate:(num->num->num)->(?156922->bool)->(?156922->num)->num)
       ((*):num->num->num)
       {}
       (f:?156922->num) =
       (neutral:(num->num->num)->num) ((*):num->num->num)) /\
  (!(x:?156961) (f:?156961->num) (s:?156961->bool).
       (FINITE:(?156961->bool)->bool) (s:?156961->bool)
       ==> (iterate:(num->num->num)->(?156961->bool)->(?156961->num)->num)
           ((*):num->num->num)
           ((x:?156961) INSERT (s:?156961->bool))
           (f:?156961->num) =
           (if (x:?156961) IN (s:?156961->bool)
            then (iterate:(num->num->num)->(?156961->bool)->(?156961->num)->num)
                 ((*):num->num->num)
                 (s:?156961->bool)
                 (f:?156961->num)
            else (f:?156961->num) (x:?156961) *
                 (iterate:(num->num->num)->(?156961->bool)->(?156961->num)->num)
                 ((*):num->num->num)
                 (s:?156961->bool)
                 (f:?156961->num))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [nproduct; GSYM NEUTRAL_MUL]),4;
|miz}));;

let NPRODUCT_EQ_1_EQ = Miz3_inline.prove
 (`!s f. FINITE s ==> (nproduct s f = 1 <=> !x. x IN s ==> f(x) = 1)`,
  ("@binding:100/fta.ml:24:4:NPRODUCT_EQ_1_EQ:0", {miz|!(s:?156998->bool) (f:?156998->num).
    (FINITE:(?156998->bool)->bool) (s:?156998->bool)
    ==> ((nproduct:(?156998->bool)->(?156998->num)->num)
         (s:?156998->bool)
         (f:?156998->num) =
         1) =
        (!(x:?156998).
             (x:?156998) IN (s:?156998->bool)
             ==> (f:?156998->num) (x:?156998) = 1) [1]
proof
  !(x:?156998) (s:?156998->bool).
      (!(f:?156998->num).
           ((nproduct:(?156998->bool)->(?156998->num)->num)
            (s:?156998->bool)
            (f:?156998->num) =
            1) =
           (!(x:?156998).
                (x:?156998) IN (s:?156998->bool)
                ==> (f:?156998->num) (x:?156998) = 1)) /\
      ~((x:?156998) IN (s:?156998->bool)) /\
      (FINITE:(?156998->bool)->bool) (s:?156998->bool)
      ==> (!(f:?156998->num).
               ((f:?156998->num) (x:?156998) = 1 /\
                (!(x:?156998).
                     (x:?156998) IN (s:?156998->bool)
                     ==> (f:?156998->num) (x:?156998) = 1)) =
               (!(x':?156998).
                    (x':?156998) = (x:?156998) \/
                    (x':?156998) IN (s:?156998->bool)
                    ==> (f:?156998->num) (x':?156998) = 1)) [2]
    by ASM_MESON_TAC [];
  (!(f:?156998->num).
       ((nproduct:(?156998->bool)->(?156998->num)->num) {}
        (f:?156998->num) =
        1) =
       (!(x:?156998).
            (x:?156998) IN {} ==> (f:?156998->num) (x:?156998) = 1)) /\
  (!(x:?156998) (s:?156998->bool).
       (!(f:?156998->num).
            ((nproduct:(?156998->bool)->(?156998->num)->num)
             (s:?156998->bool)
             (f:?156998->num) =
             1) =
            (!(x:?156998).
                 (x:?156998) IN (s:?156998->bool)
                 ==> (f:?156998->num) (x:?156998) = 1)) /\
       ~((x:?156998) IN (s:?156998->bool)) /\
       (FINITE:(?156998->bool)->bool) (s:?156998->bool)
       ==> (!(f:?156998->num).
                ((nproduct:(?156998->bool)->(?156998->num)->num)
                 ((x:?156998) INSERT (s:?156998->bool))
                 (f:?156998->num) =
                 1) =
                (!(x':?156998).
                     (x':?156998) IN
                     (x:?156998) INSERT (s:?156998->bool)
                     ==> (f:?156998->num) (x':?156998) = 1))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (ASM_SIMP_TAC [NPRODUCT_CLAUSES; IN_INSERT; MULT_EQ_1; NOT_IN_EMPTY]),2;
  !(s:?156998->bool).
      (FINITE:(?156998->bool)->bool) (s:?156998->bool)
      ==> (!(f:?156998->num).
               ((nproduct:(?156998->bool)->(?156998->num)->num)
                (s:?156998->bool)
                (f:?156998->num) =
                1) =
               (!(x:?156998).
                    (x:?156998) IN (s:?156998->bool)
                    ==> (f:?156998->num) (x:?156998) = 1)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),3;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),4;
|miz}));;

let NPRODUCT_SPLITOFF = Miz3_inline.prove
 (`!x:A f s. FINITE s
             ==> nproduct s f =
                 (if x IN s then f(x) else 1) * nproduct (s DELETE x) f`,
  ("@binding:100/fta.ml:31:4:NPRODUCT_SPLITOFF:0", {miz|!(x:A) (f:A->num) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool)
    ==> (nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) =
        (if (x:A) IN (s:A->bool) then (f:A->num) (x:A) else 1) *
        (nproduct:(A->bool)->(A->num)->num) ((s:A->bool) DELETE (x:A))
        (f:A->num) [1]
proof
  !(s:A->bool) (x:A) (f:A->num).
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) =
          (if (x:A) IN (s:A->bool) then (f:A->num) (x:A) else 1) *
          (nproduct:(A->bool)->(A->num)->num)
          ((s:A->bool) DELETE (x:A))
          (f:A->num) [2]
  proof
    let s be A->bool;
    let x be A;
    let f be A->num;
    assume (FINITE:(A->bool)->bool) (s:A->bool) [3];
    (x:A) IN (s:A->bool)
    ==> (nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) =
        (f:A->num) (x:A) *
        (nproduct:(A->bool)->(A->num)->num) ((s:A->bool) DELETE (x:A))
        (f:A->num) [4]
    proof
      assume (x:A) IN (s:A->bool) [5];
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (x:A) IN (s:A->bool)
      ==> (s:A->bool) = (x:A) INSERT ((s:A->bool) DELETE (x:A)) [6]
        by SET_TAC [];
      (s:A->bool) = (x:A) INSERT ((s:A->bool) DELETE (x:A)) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (POP_ASSUM MP_TAC)),3,5,6;
      (nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) =
      (f:A->num) (x:A) *
      (nproduct:(A->bool)->(A->num)->num) ((s:A->bool) DELETE (x:A))
      (f:A->num) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SUBGOAL_THEN (parse_term "s = (x:A) INSERT (s DELETE x)")
  (fun th ->
     then_ (GEN_REWRITE_TAC ((o) LAND_CONV LAND_CONV) [th])
       (ASM_SIMP_TAC [NPRODUCT_CLAUSES; FINITE_DELETE; IN_DELETE]))),3,5,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC
  [MULT_CLAUSES; SET_RULE (parse_term "~(x IN s) ==> s DELETE x = s")]),3,5,8;
    ~((x:A) IN (s:A->bool))
    ==> (nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) =
        1 *
        (nproduct:(A->bool)->(A->num)->num) ((s:A->bool) DELETE (x:A))
        (f:A->num) [9]
    proof
      assume ~((x:A) IN (s:A->bool)) [10];
    qed
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC
  [MULT_CLAUSES; SET_RULE (parse_term "~(x IN s) ==> s DELETE x = s")]),3,10;
  qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),3,4,9;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let NPRODUCT_SPLITOFF_HACK = Miz3_inline.prove
 (`!x:A f s. nproduct s f =
             if FINITE s then
               (if x IN s then f(x) else 1) * nproduct (s DELETE x) f
             else nproduct s f`,
  ("@binding:100/fta.ml:42:4:NPRODUCT_SPLITOFF_HACK:0", {miz|!(x:A) (f:A->num) (s:A->bool).
    (nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) =
    (if (FINITE:(A->bool)->bool) (s:A->bool)
     then (if (x:A) IN (s:A->bool) then (f:A->num) (x:A) else 1) *
          (nproduct:(A->bool)->(A->num)->num)
          ((s:A->bool) DELETE (x:A))
          (f:A->num)
     else (nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num)) [1]
proof
  !(x:A) (s:A->bool) (f:A->num).
      (nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num) =
      (if (FINITE:(A->bool)->bool) (s:A->bool)
       then (if (x:A) IN (s:A->bool) then (f:A->num) (x:A) else 1) *
            (nproduct:(A->bool)->(A->num)->num)
            ((s:A->bool) DELETE (x:A))
            (f:A->num)
       else (nproduct:(A->bool)->(A->num)->num) (s:A->bool) (f:A->num)) [2]
  proof
    let x be A;
    let s be A->bool;
    let f be A->num;
  qed by MESON_TAC [NPRODUCT_SPLITOFF];
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let NPRODUCT_EQ = Miz3_inline.prove
 (`!f g s. FINITE s /\ (!x. x IN s ==> f x = g x)
           ==> nproduct s f = nproduct s g`,
  ("@binding:100/fta.ml:49:4:NPRODUCT_EQ:0", {miz|!(f:?157139->num) (g:?157139->num) (s:?157139->bool).
    (FINITE:(?157139->bool)->bool) (s:?157139->bool) /\
    (!(x:?157139).
         (x:?157139) IN (s:?157139->bool)
         ==> (f:?157139->num) (x:?157139) =
             (g:?157139->num) (x:?157139))
    ==> (nproduct:(?157139->bool)->(?157139->num)->num)
        (s:?157139->bool)
        (f:?157139->num) =
        (nproduct:(?157139->bool)->(?157139->num)->num)
        (s:?157139->bool)
        (g:?157139->num) [1]
proof
  let f be ?157139->num;
  !(g:?157139->num) (s:?157139->bool).
      (FINITE:(?157139->bool)->bool) (s:?157139->bool) /\
      (!(x:?157139).
           (x:?157139) IN (s:?157139->bool)
           ==> (f:?157139->num) (x:?157139) =
               (g:?157139->num) (x:?157139))
      ==> (nproduct:(?157139->bool)->(?157139->num)->num)
          (s:?157139->bool)
          (f:?157139->num) =
          (nproduct:(?157139->bool)->(?157139->num)->num)
          (s:?157139->bool)
          (g:?157139->num) [2]
  proof
    let g be ?157139->num;
    ((!(x:?157139).
    (x:?157139) IN {}
    ==> (f:?157139->num) (x:?157139) = (g:?157139->num) (x:?157139))
    ==> (nproduct:(?157139->bool)->(?157139->num)->num) {} (f:?157139->num) =
    (nproduct:(?157139->bool)->(?157139->num)->num) {} (g:?157139->num)) /\
    (!(x:?157139) (s:?157139->bool).
    ((!(x:?157139).
     (x:?157139) IN (s:?157139->bool)
     ==> (f:?157139->num) (x:?157139) = (g:?157139->num) (x:?157139))
    ==> (nproduct:(?157139->bool)->(?157139->num)->num) (s:?157139->bool)
    (f:?157139->num) =
    (nproduct:(?157139->bool)->(?157139->num)->num) (s:?157139->bool)
    (g:?157139->num)) /\
    ~((x:?157139) IN (s:?157139->bool)) /\
    (FINITE:(?157139->bool)->bool) (s:?157139->bool)
    ==> (!(x':?157139).
        (x':?157139) IN (x:?157139) INSERT (s:?157139->bool)
        ==> (f:?157139->num) (x':?157139) =
            (g:?157139->num) (x':?157139))
    ==> (nproduct:(?157139->bool)->(?157139->num)->num)
    ((x:?157139) INSERT (s:?157139->bool))
    (f:?157139->num) =
    (nproduct:(?157139->bool)->(?157139->num)->num)
    ((x:?157139) INSERT (s:?157139->bool))
    (g:?157139->num)) [3] by SIMP_TAC [NPRODUCT_CLAUSES; IN_INSERT];
    !(s:?157139->bool).
        (FINITE:(?157139->bool)->bool) (s:?157139->bool)
        ==> (!(x:?157139).
                 (x:?157139) IN (s:?157139->bool)
                 ==> (f:?157139->num) (x:?157139) =
                     (g:?157139->num) (x:?157139))
        ==> (nproduct:(?157139->bool)->(?157139->num)->num)
            (s:?157139->bool)
            (f:?157139->num) =
            (nproduct:(?157139->bool)->(?157139->num)->num)
            (s:?157139->bool)
            (g:?157139->num) [4]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ]),4;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let NPRODUCT_EQ_GEN = Miz3_inline.prove
 (`!f g s t. FINITE s /\ s = t /\ (!x. x IN s ==> f x = g x)
             ==> nproduct s f = nproduct t g`,
  ("@binding:100/fta.ml:56:4:NPRODUCT_EQ_GEN:0", {miz|!(f:?157190->num) (g:?157190->num) (s:?157190->bool) (t:?157190->bool).
    (FINITE:(?157190->bool)->bool) (s:?157190->bool) /\
    (s:?157190->bool) = (t:?157190->bool) /\
    (!(x:?157190).
         (x:?157190) IN (s:?157190->bool)
         ==> (f:?157190->num) (x:?157190) =
             (g:?157190->num) (x:?157190))
    ==> (nproduct:(?157190->bool)->(?157190->num)->num)
        (s:?157190->bool)
        (f:?157190->num) =
        (nproduct:(?157190->bool)->(?157190->num)->num)
        (t:?157190->bool)
        (g:?157190->num) [1] by MESON_TAC [NPRODUCT_EQ];
|miz}));;

let PRIME_DIVIDES_NPRODUCT = Miz3_inline.prove
 (`!p s f. prime p /\ FINITE s /\ p divides (nproduct s f)
           ==> ?x. x IN s /\ p divides (f x)`,
  ("@binding:100/fta.ml:61:4:PRIME_DIVIDES_NPRODUCT:0", {miz|!(p:num) (s:?157240->bool) (f:?157240->num).
    (prime:num->bool) (p:num) /\
    (FINITE:(?157240->bool)->bool) (s:?157240->bool) /\
    (num_divides:num->num->bool) (p:num)
    ((nproduct:(?157240->bool)->(?157240->num)->num) (s:?157240->bool)
    (f:?157240->num))
    ==> (?(x:?157240).
             (x:?157240) IN (s:?157240->bool) /\
             (num_divides:num->num->bool) (p:num)
             ((f:?157240->num) (x:?157240))) [1]
proof
  let p be num;
  (prime:num->bool) (p:num)
  ==> (!(s:?157240->bool).
           (FINITE:(?157240->bool)->bool) (s:?157240->bool)
           ==> (!(f:?157240->num).
                    (num_divides:num->num->bool) (p:num)
                    ((nproduct:(?157240->bool)->(?157240->num)->num)
                     (s:?157240->bool)
                    (f:?157240->num))
                    ==> (?(x:?157240).
                             (x:?157240) IN (s:?157240->bool) /\
                             (num_divides:num->num->bool) (p:num)
                             ((f:?157240->num) (x:?157240))))) [2]
  proof
    assume (prime:num->bool) (p:num) [3];
    ~(num_divides:num->num->bool) (p:num) 1 /\
    (!(x:?157240) (s:?157240->bool).
         (!(f:?157240->num).
              (num_divides:num->num->bool) (p:num)
              ((nproduct:(?157240->bool)->(?157240->num)->num)
               (s:?157240->bool)
              (f:?157240->num))
              ==> (?(x:?157240).
                       (x:?157240) IN (s:?157240->bool) /\
                       (num_divides:num->num->bool) (p:num)
                       ((f:?157240->num) (x:?157240)))) /\
         ~((x:?157240) IN (s:?157240->bool)) /\
         (FINITE:(?157240->bool)->bool) (s:?157240->bool)
         ==> (!(f:?157240->num).
                  (num_divides:num->num->bool) (p:num)
                  ((f:?157240->num) (x:?157240) *
                   (nproduct:(?157240->bool)->(?157240->num)->num)
                   (s:?157240->bool)
                   (f:?157240->num))
                  ==> (?(x':?157240).
                           ((x':?157240) = (x:?157240) \/
                            (x':?157240) IN (s:?157240->bool)) /\
                           (num_divides:num->num->bool) (p:num)
                           ((f:?157240->num) (x':?157240))))) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [PRIME_DIVPROD; DIVIDES_ONE; PRIME_1]),3;
    (!(f:?157240->num).
         (num_divides:num->num->bool) (p:num)
         ((nproduct:(?157240->bool)->(?157240->num)->num) {}
         (f:?157240->num))
         ==> (?(x:?157240).
                  (x:?157240) IN {} /\
                  (num_divides:num->num->bool) (p:num)
                  ((f:?157240->num) (x:?157240)))) /\
    (!(x:?157240) (s:?157240->bool).
         (!(f:?157240->num).
              (num_divides:num->num->bool) (p:num)
              ((nproduct:(?157240->bool)->(?157240->num)->num)
               (s:?157240->bool)
              (f:?157240->num))
              ==> (?(x:?157240).
                       (x:?157240) IN (s:?157240->bool) /\
                       (num_divides:num->num->bool) (p:num)
                       ((f:?157240->num) (x:?157240)))) /\
         ~((x:?157240) IN (s:?157240->bool)) /\
         (FINITE:(?157240->bool)->bool) (s:?157240->bool)
         ==> (!(f:?157240->num).
                  (num_divides:num->num->bool) (p:num)
                  ((nproduct:(?157240->bool)->(?157240->num)->num)
                   ((x:?157240) INSERT (s:?157240->bool))
                  (f:?157240->num))
                  ==> (?(x':?157240).
                           (x':?157240) IN
                           (x:?157240) INSERT (s:?157240->bool) /\
                           (num_divides:num->num->bool) (p:num)
                           ((f:?157240->num) (x':?157240))))) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [NPRODUCT_CLAUSES; IN_INSERT; NOT_IN_EMPTY]),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),3,5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_CONJ; RIGHT_FORALL_IMP_THM]),2;
|miz}));;

let NPRODUCT_CANCEL_PRIME = Miz3_inline.prove
 (`!s p m f j.
        p EXP j * nproduct (s DELETE p) (\p. p EXP (f p)) = p * m
        ==> prime p /\ FINITE s /\ (!x. x IN s ==> prime x)
            ==> ~(j = 0) /\
                p EXP (j - 1) * nproduct (s DELETE p) (\p. p EXP (f p)) = m`,
  ("@binding:100/fta.ml:69:4:NPRODUCT_CANCEL_PRIME:0", {miz|!(s:num->bool) (p:num) (m:num) (f:num->num) (j:num).
    (p:num) EXP (j:num) *
    (nproduct:(num->bool)->(num->num)->num)
    ((s:num->bool) DELETE (p:num))
    (\(p:num). (p:num) EXP (f:num->num) (p:num)) =
    (p:num) * (m:num)
    ==> (prime:num->bool) (p:num) /\
        (FINITE:(num->bool)->bool) (s:num->bool) /\
        (!(x:num).
             (x:num) IN (s:num->bool) ==> (prime:num->bool) (x:num))
    ==> ~((j:num) = 0) /\
        (p:num) EXP ((j:num) - 1) *
        (nproduct:(num->bool)->(num->num)->num)
        ((s:num->bool) DELETE (p:num))
        (\(p:num). (p:num) EXP (f:num->num) (p:num)) =
        (m:num) [1]
proof
  !(j:num) (p:num) (m:num) (s:num->bool) (f:num->num).
      (p:num) EXP (j:num) *
      (nproduct:(num->bool)->(num->num)->num)
      ((s:num->bool) DELETE (p:num))
      (\(p:num). (p:num) EXP (f:num->num) (p:num)) =
      (p:num) * (m:num)
      ==> (prime:num->bool) (p:num) /\
          (FINITE:(num->bool)->bool) (s:num->bool) /\
          (!(x:num).
               (x:num) IN (s:num->bool) ==> (prime:num->bool) (x:num))
      ==> ~((j:num) = 0) /\
          (p:num) EXP ((j:num) - 1) *
          (nproduct:(num->bool)->(num->num)->num)
          ((s:num->bool) DELETE (p:num))
          (\(p:num). (p:num) EXP (f:num->num) (p:num)) =
          (m:num) [2]
  proof
    let j p m be num;
    let s be num->bool;
    let f be num->num;
    (j:num) = 0
    ==> (p:num) EXP (j:num) *
        (nproduct:(num->bool)->(num->num)->num)
        ((s:num->bool) DELETE (p:num))
        (\(p:num). (p:num) EXP (f:num->num) (p:num)) =
        (p:num) * (m:num)
    ==> (prime:num->bool) (p:num) /\
        (FINITE:(num->bool)->bool) (s:num->bool) /\
        (!(x:num).
             (x:num) IN (s:num->bool) ==> (prime:num->bool) (x:num))
    ==> ~((j:num) = 0) /\
        (p:num) EXP ((j:num) - 1) *
        (nproduct:(num->bool)->(num->num)->num)
        ((s:num->bool) DELETE (p:num))
        (\(p:num). (p:num) EXP (f:num->num) (p:num)) =
        (m:num) [3]
    proof
      assume (j:num) = 0 [4];
      (nproduct:(num->bool)->(num->num)->num)
      ((s:num->bool) DELETE (p:num))
      (\(p:num). (p:num) EXP (f:num->num) (p:num)) =
      (p:num) * (m:num)
      ==> (!(x:num).
               (x:num) IN (s:num->bool) ==> (prime:num->bool) (x:num))
      ==> (FINITE:(num->bool)->bool) (s:num->bool)
      ==> (prime:num->bool) (p:num)
      ==> (F:bool) [5]
      proof
        assume (nproduct:(num->bool)->(num->num)->num)
               ((s:num->bool) DELETE (p:num))
               (\(p:num). (p:num) EXP (f:num->num) (p:num)) =
               (p:num) * (m:num) [6];
        assume !(x:num).
                   (x:num) IN (s:num->bool)
                   ==> (prime:num->bool) (x:num) [7];
        assume (FINITE:(num->bool)->bool) (s:num->bool) [8];
        assume (prime:num->bool) (p:num) [9];
        (prime:num->bool) (p:num) /\
        (FINITE:(num->bool)->bool) ((s:num->bool) DELETE (p:num)) /\
        (num_divides:num->num->bool) (p:num)
        ((nproduct:(num->bool)->(num->num)->num)
         ((s:num->bool) DELETE (p:num))
        (\(p:num). (p:num) EXP (f:num->num) (p:num))) [10]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [divides; FINITE_DELETE]),4,9,8,7,6;
        ~(?(x:num).
              ((x:num) IN (s:num->bool) /\ ~((x:num) = (p:num))) /\
              (num_divides:num->num->bool) (p:num)
              ((x:num) EXP (f:num->num) (x:num))) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_1; prime; PRIME_DIVEXP]),4,9,8,7,6;
        (?(x:num).
             (x:num) IN (s:num->bool) DELETE (p:num) /\
             (num_divides:num->num->bool) (p:num)
             ((\(p:num). (p:num) EXP (f:num->num) (p:num)) (x:num)))
        ==> (F:bool) [12]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_DELETE])),4,9,8,7,6,11;
        ((prime:num->bool) (p:num) /\
         (FINITE:(num->bool)->bool) ((s:num->bool) DELETE (p:num)) /\
         (num_divides:num->num->bool) (p:num)
         ((nproduct:(num->bool)->(num->num)->num)
          ((s:num->bool) DELETE (p:num))
         (\(p:num). (p:num) EXP (f:num->num) (p:num)))
         ==> (?(x:num).
                  (x:num) IN (s:num->bool) DELETE (p:num) /\
                  (num_divides:num->num->bool) (p:num)
                  ((\(p:num). (p:num) EXP (f:num->num) (p:num))
                  (x:num))))
        ==> (F:bool) [13]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ANTS_TAC)),4,9,8,7,6,10,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "p:num";
     parse_term "s DELETE (p:num)";
     parse_term "\\p. p EXP (f p)"] PRIME_DIVIDES_NPRODUCT)),4,9,8,7,6,13;
      (prime:num->bool) (p:num) /\
      (FINITE:(num->bool)->bool) (s:num->bool) /\
      (!(x:num).
           (x:num) IN (s:num->bool) ==> (prime:num->bool) (x:num))
      ==> ~((nproduct:(num->bool)->(num->num)->num)
            ((s:num->bool) DELETE (p:num))
            (\(p:num). (p:num) EXP (f:num->num) (p:num)) =
            (p:num) * (m:num)) [14]
        by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),4,5;
      ~ ~((prime:num->bool) (p:num) /\
          (FINITE:(num->bool)->bool) (s:num->bool) /\
          (!(x:num).
               (x:num) IN (s:num->bool) ==> (prime:num->bool) (x:num)))
      ==> ~((p:num) EXP 0 *
            (nproduct:(num->bool)->(num->num)->num)
            ((s:num->bool) DELETE (p:num))
            (\(p:num). (p:num) EXP (f:num->num) (p:num)) =
            (p:num) * (m:num)) [15]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [EXP; MULT_CLAUSES]),4,14;
      (p:num) EXP 0 *
      (nproduct:(num->bool)->(num->num)->num)
      ((s:num->bool) DELETE (p:num))
      (\(p:num). (p:num) EXP (f:num->num) (p:num)) =
      (p:num) * (m:num)
      ==> ~((prime:num->bool) (p:num) /\
            (FINITE:(num->bool)->bool) (s:num->bool) /\
            (!(x:num).
                 (x:num) IN (s:num->bool) ==> (prime:num->bool) (x:num))) [16]
        by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [GSYM CONTRAPOS_THM]),4,15;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,16;
    ~((j:num) = 0)
    ==> (p:num) EXP (j:num) *
        (nproduct:(num->bool)->(num->num)->num)
        ((s:num->bool) DELETE (p:num))
        (\(p:num). (p:num) EXP (f:num->num) (p:num)) =
        (p:num) * (m:num)
    ==> (prime:num->bool) (p:num) /\
        (FINITE:(num->bool)->bool) (s:num->bool) /\
        (!(x:num).
             (x:num) IN (s:num->bool) ==> (prime:num->bool) (x:num))
    ==> ~((j:num) = 0) /\
        (p:num) EXP ((j:num) - 1) *
        (nproduct:(num->bool)->(num->num)->num)
        ((s:num->bool) DELETE (p:num))
        (\(p:num). (p:num) EXP (f:num->num) (p:num)) =
        (m:num) [17]
    proof
      assume ~((j:num) = 0) [18];
      (p:num) = 0 \/
      (p:num) EXP ((j:num) - 1) *
      (nproduct:(num->bool)->(num->num)->num)
      ((s:num->bool) DELETE (p:num))
      (\(p:num). (p:num) EXP (f:num->num) (p:num)) =
      (m:num)
      ==> (prime:num->bool) (p:num) /\
          (FINITE:(num->bool)->bool) (s:num->bool) /\
          (!(x:num).
               (x:num) IN (s:num->bool) ==> (prime:num->bool) (x:num))
      ==> (p:num) EXP ((j:num) - 1) *
          (nproduct:(num->bool)->(num->num)->num)
          ((s:num->bool) DELETE (p:num))
          (\(p:num). (p:num) EXP (f:num->num) (p:num)) =
          (m:num) [19] by MESON_TAC [PRIME_0];
      (p:num) EXP (SUC:num->num) ((j:num) - 1) *
      (nproduct:(num->bool)->(num->num)->num)
      ((s:num->bool) DELETE (p:num))
      (\(p:num). (p:num) EXP (f:num->num) (p:num)) =
      (p:num) * (m:num)
      ==> (prime:num->bool) (p:num) /\
          (FINITE:(num->bool)->bool) (s:num->bool) /\
          (!(x:num).
               (x:num) IN (s:num->bool) ==> (prime:num->bool) (x:num))
      ==> (p:num) EXP ((SUC:num->num) ((j:num) - 1) - 1) *
          (nproduct:(num->bool)->(num->num)->num)
          ((s:num->bool) DELETE (p:num))
          (\(p:num). (p:num) EXP (f:num->num) (p:num)) =
          (m:num) [20]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUC_SUB1; EXP; GSYM MULT_ASSOC; EQ_MULT_LCANCEL]),19;
      (p:num) EXP (j:num) *
      (nproduct:(num->bool)->(num->num)->num)
      ((s:num->bool) DELETE (p:num))
      (\(p:num). (p:num) EXP (f:num->num) (p:num)) =
      (p:num) * (m:num)
      ==> (prime:num->bool) (p:num) /\
          (FINITE:(num->bool)->bool) (s:num->bool) /\
          (!(x:num).
               (x:num) IN (s:num->bool) ==> (prime:num->bool) (x:num))
      ==> (p:num) EXP ((j:num) - 1) *
          (nproduct:(num->bool)->(num->num)->num)
          ((s:num->bool) DELETE (p:num))
          (\(p:num). (p:num) EXP (f:num->num) (p:num)) =
          (m:num) [21]
        by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM
  ((o) SUBST1_TAC
     (MATCH_MP (ARITH_RULE (parse_term "~(j = 0) ==> j = SUC(j - 1)"))))),18,20;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),18,21;
  qed
    by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "j = 0")),3,17;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Fundamental Theorem of Arithmetic.                                        *)
(* ------------------------------------------------------------------------- *)

let FTA = Miz3_inline.prove
 (`!n. ~(n = 0)
       ==> ?!i. FINITE {p | ~(i p = 0)} /\
                (!p. ~(i p = 0) ==> prime p) /\
                n = nproduct {p | ~(i p = 0)} (\p. p EXP (i p))`,
  ("@binding:100/fta.ml:92:4:FTA:0", {miz|(((!) :(num->bool)->bool)
 (\(n :num).
  ((((==>) :bool->bool->bool)
    (((~) :bool->bool)
     ((((=) :num->num->bool) (n :num)) ((NUMERAL :num->num) (_0 :num)))))
   (((?!) :((num->num)->bool)->bool)
    (\(i :num->num).
     ((((/\) :bool->bool->bool)
       ((FINITE :(num->bool)->bool)
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(p :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              (((~) :bool->bool)
               ((((=) :num->num->bool) ((i :num->num) (p :num)))
                ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
      ((((/\) :bool->bool->bool)
        (((!) :(num->bool)->bool)
         (\(p :num).
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((=) :num->num->bool) ((i :num->num) (p :num)))
              ((NUMERAL :num->num) (_0 :num)))))
           ((prime :num->bool) (p :num))))))
       ((((=) :num->num->bool) (n :num))
        (((nproduct :(num->bool)->(num->num)->num)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(p :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                (((~) :bool->bool)
                 ((((=) :num->num->bool) ((i :num->num) (p :num)))
                  ((NUMERAL :num->num) (_0 :num))))) (p :num)))))))
         (\(p :num).
          ((((EXP) :num->num->num) (p :num)) ((i :num->num) (p :num))))))))))))) [1]
proof
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((==>) :bool->bool->bool)
      (((!) :(num->bool)->bool)
       (\(m :num).
        ((((==>) :bool->bool->bool)
          ((((<) :num->num->bool) (m :num)) (n :num)))
         ((((==>) :bool->bool->bool)
           (((~) :bool->bool)
            ((((=) :num->num->bool) (m :num))
             ((NUMERAL :num->num) (_0 :num)))))
          ((((/\) :bool->bool->bool)
            (((?) :((num->num)->bool)->bool)
             (\(i :num->num).
              ((((/\) :bool->bool->bool)
                ((FINITE :(num->bool)->bool)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       (((~) :bool->bool)
                        ((((=) :num->num->bool)
                          ((i :num->num) (p :num)))
                         ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
               ((((/\) :bool->bool->bool)
                 (((!) :(num->bool)->bool)
                  (\(p :num).
                   ((((==>) :bool->bool->bool)
                     (((~) :bool->bool)
                      ((((=) :num->num->bool) ((i :num->num) (p :num)))
                       ((NUMERAL :num->num) (_0 :num)))))
                    ((prime :num->bool) (p :num))))))
                ((((=) :num->num->bool)
                  (((nproduct :(num->bool)->(num->num)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(p :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((i :num->num) (p :num)))
                            ((NUMERAL :num->num) (_0 :num)))))
                         (p :num)))))))
                   (\(p :num).
                    ((((EXP) :num->num->num) (p :num))
                     ((i :num->num) (p :num)))))) (m :num)))))))
           (((!) :((num->num)->bool)->bool)
            (\(i :num->num).
             (((!) :((num->num)->bool)->bool)
              (\(x' :num->num).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((FINITE :(num->bool)->bool)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(p :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((i :num->num) (p :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           (p :num))))))))
                    ((((/\) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(p :num).
                        ((((==>) :bool->bool->bool)
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((i :num->num) (p :num)))
                            ((NUMERAL :num->num) (_0 :num)))))
                         ((prime :num->bool) (p :num))))))
                     ((((=) :num->num->bool)
                       (((nproduct :(num->bool)->(num->num)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(p :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((i :num->num) (p :num)))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              (p :num)))))))
                        (\(p :num).
                         ((((EXP) :num->num->num) (p :num))
                          ((i :num->num) (p :num)))))) (m :num)))))
                  ((((/\) :bool->bool->bool)
                    ((FINITE :(num->bool)->bool)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(p :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((x' :num->num) (p :num)))
                             ((NUMERAL :num->num) (_0 :num)))))
                          (p :num))))))))
                   ((((/\) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(p :num).
                       ((((==>) :bool->bool->bool)
                         (((~) :bool->bool)
                          ((((=) :num->num->bool)
                            ((x' :num->num) (p :num)))
                           ((NUMERAL :num->num) (_0 :num)))))
                        ((prime :num->bool) (p :num))))))
                    ((((=) :num->num->bool)
                      (((nproduct :(num->bool)->(num->num)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              (((~) :bool->bool)
                               ((((=) :num->num->bool)
                                 ((x' :num->num) (p :num)))
                                ((NUMERAL :num->num) (_0 :num)))))
                             (p :num)))))))
                       (\(p :num).
                        ((((EXP) :num->num->num) (p :num))
                         ((x' :num->num) (p :num)))))) (m :num))))))
                ((((=) :(num->num)->(num->num)->bool) (i :num->num))
                 (x' :num->num)))))))))))))
     ((((==>) :bool->bool->bool)
       (((~) :bool->bool)
        ((((=) :num->num->bool) (n :num))
         ((NUMERAL :num->num) (_0 :num)))))
      ((((/\) :bool->bool->bool)
        (((?) :((num->num)->bool)->bool)
         (\(i :num->num).
          ((((/\) :bool->bool->bool)
            ((FINITE :(num->bool)->bool)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   (((~) :bool->bool)
                    ((((=) :num->num->bool) ((i :num->num) (p :num)))
                     ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(num->bool)->bool)
              (\(p :num).
               ((((==>) :bool->bool->bool)
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) ((i :num->num) (p :num)))
                   ((NUMERAL :num->num) (_0 :num)))))
                ((prime :num->bool) (p :num))))))
            ((((=) :num->num->bool)
              (((nproduct :(num->bool)->(num->num)->num)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      (((~) :bool->bool)
                       ((((=) :num->num->bool)
                         ((i :num->num) (p :num)))
                        ((NUMERAL :num->num) (_0 :num))))) (p :num)))))))
               (\(p :num).
                ((((EXP) :num->num->num) (p :num))
                 ((i :num->num) (p :num)))))) (n :num)))))))
       (((!) :((num->num)->bool)->bool)
        (\(i :num->num).
         (((!) :((num->num)->bool)->bool)
          (\(x' :num->num).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((FINITE :(num->bool)->bool)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(p :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        (((~) :bool->bool)
                         ((((=) :num->num->bool)
                           ((i :num->num) (p :num)))
                          ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(p :num).
                    ((((==>) :bool->bool->bool)
                      (((~) :bool->bool)
                       ((((=) :num->num->bool)
                         ((i :num->num) (p :num)))
                        ((NUMERAL :num->num) (_0 :num)))))
                     ((prime :num->bool) (p :num))))))
                 ((((=) :num->num->bool)
                   (((nproduct :(num->bool)->(num->num)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(p :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((i :num->num) (p :num)))
                             ((NUMERAL :num->num) (_0 :num)))))
                          (p :num)))))))
                    (\(p :num).
                     ((((EXP) :num->num->num) (p :num))
                      ((i :num->num) (p :num)))))) (n :num)))))
              ((((/\) :bool->bool->bool)
                ((FINITE :(num->bool)->bool)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       (((~) :bool->bool)
                        ((((=) :num->num->bool)
                          ((x' :num->num) (p :num)))
                         ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
               ((((/\) :bool->bool->bool)
                 (((!) :(num->bool)->bool)
                  (\(p :num).
                   ((((==>) :bool->bool->bool)
                     (((~) :bool->bool)
                      ((((=) :num->num->bool)
                        ((x' :num->num) (p :num)))
                       ((NUMERAL :num->num) (_0 :num)))))
                    ((prime :num->bool) (p :num))))))
                ((((=) :num->num->bool)
                  (((nproduct :(num->bool)->(num->num)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(p :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((x' :num->num) (p :num)))
                            ((NUMERAL :num->num) (_0 :num)))))
                         (p :num)))))))
                   (\(p :num).
                    ((((EXP) :num->num->num) (p :num))
                     ((x' :num->num) (p :num)))))) (n :num))))))
            ((((=) :(num->num)->(num->num)->bool) (i :num->num))
             (x' :num->num)))))))))))) [2]
  proof
    let n be num;
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       ((((=) :num->num->bool) (n :num))
        ((NUMERAL :num->num) (_0 :num)))))
     ((((==>) :bool->bool->bool)
       (((!) :(num->bool)->bool)
        (\(m :num).
         ((((==>) :bool->bool->bool)
           ((((<) :num->num->bool) (m :num)) (n :num)))
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((=) :num->num->bool) (m :num))
              ((NUMERAL :num->num) (_0 :num)))))
           ((((/\) :bool->bool->bool)
             (((?) :((num->num)->bool)->bool)
              (\(i :num->num).
               ((((/\) :bool->bool->bool)
                 ((FINITE :(num->bool)->bool)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(p :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        (((~) :bool->bool)
                         ((((=) :num->num->bool)
                           ((i :num->num) (p :num)))
                          ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(p :num).
                    ((((==>) :bool->bool->bool)
                      (((~) :bool->bool)
                       ((((=) :num->num->bool)
                         ((i :num->num) (p :num)))
                        ((NUMERAL :num->num) (_0 :num)))))
                     ((prime :num->bool) (p :num))))))
                 ((((=) :num->num->bool)
                   (((nproduct :(num->bool)->(num->num)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(p :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((i :num->num) (p :num)))
                             ((NUMERAL :num->num) (_0 :num)))))
                          (p :num)))))))
                    (\(p :num).
                     ((((EXP) :num->num->num) (p :num))
                      ((i :num->num) (p :num)))))) (m :num)))))))
            (((!) :((num->num)->bool)->bool)
             (\(i :num->num).
              (((!) :((num->num)->bool)->bool)
               (\(x' :num->num).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((FINITE :(num->bool)->bool)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(p :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             (((~) :bool->bool)
                              ((((=) :num->num->bool)
                                ((i :num->num) (p :num)))
                               ((NUMERAL :num->num) (_0 :num)))))
                            (p :num))))))))
                     ((((/\) :bool->bool->bool)
                       (((!) :(num->bool)->bool)
                        (\(p :num).
                         ((((==>) :bool->bool->bool)
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((i :num->num) (p :num)))
                             ((NUMERAL :num->num) (_0 :num)))))
                          ((prime :num->bool) (p :num))))))
                      ((((=) :num->num->bool)
                        (((nproduct :(num->bool)->(num->num)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(p :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((i :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               (p :num)))))))
                         (\(p :num).
                          ((((EXP) :num->num->num) (p :num))
                           ((i :num->num) (p :num)))))) (m :num)))))
                   ((((/\) :bool->bool->bool)
                     ((FINITE :(num->bool)->bool)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(p :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((x' :num->num) (p :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           (p :num))))))))
                    ((((/\) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(p :num).
                        ((((==>) :bool->bool->bool)
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((x' :num->num) (p :num)))
                            ((NUMERAL :num->num) (_0 :num)))))
                         ((prime :num->bool) (p :num))))))
                     ((((=) :num->num->bool)
                       (((nproduct :(num->bool)->(num->num)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(p :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((x' :num->num) (p :num)))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              (p :num)))))))
                        (\(p :num).
                         ((((EXP) :num->num->num) (p :num))
                          ((x' :num->num) (p :num)))))) (m :num))))))
                 ((((=) :(num->num)->(num->num)->bool) (i :num->num))
                  (x' :num->num)))))))))))))
      ((((/\) :bool->bool->bool)
        (((?) :((num->num)->bool)->bool)
         (\(i :num->num).
          ((((/\) :bool->bool->bool)
            ((FINITE :(num->bool)->bool)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   (((~) :bool->bool)
                    ((((=) :num->num->bool) ((i :num->num) (p :num)))
                     ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
           ((((/\) :bool->bool->bool)
             (((!) :(num->bool)->bool)
              (\(p :num).
               ((((==>) :bool->bool->bool)
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) ((i :num->num) (p :num)))
                   ((NUMERAL :num->num) (_0 :num)))))
                ((prime :num->bool) (p :num))))))
            ((((=) :num->num->bool)
              (((nproduct :(num->bool)->(num->num)->num)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      (((~) :bool->bool)
                       ((((=) :num->num->bool)
                         ((i :num->num) (p :num)))
                        ((NUMERAL :num->num) (_0 :num))))) (p :num)))))))
               (\(p :num).
                ((((EXP) :num->num->num) (p :num))
                 ((i :num->num) (p :num)))))) (n :num)))))))
       (((!) :((num->num)->bool)->bool)
        (\(i :num->num).
         (((!) :((num->num)->bool)->bool)
          (\(x' :num->num).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((FINITE :(num->bool)->bool)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(p :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        (((~) :bool->bool)
                         ((((=) :num->num->bool)
                           ((i :num->num) (p :num)))
                          ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(p :num).
                    ((((==>) :bool->bool->bool)
                      (((~) :bool->bool)
                       ((((=) :num->num->bool)
                         ((i :num->num) (p :num)))
                        ((NUMERAL :num->num) (_0 :num)))))
                     ((prime :num->bool) (p :num))))))
                 ((((=) :num->num->bool)
                   (((nproduct :(num->bool)->(num->num)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(p :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((i :num->num) (p :num)))
                             ((NUMERAL :num->num) (_0 :num)))))
                          (p :num)))))))
                    (\(p :num).
                     ((((EXP) :num->num->num) (p :num))
                      ((i :num->num) (p :num)))))) (n :num)))))
              ((((/\) :bool->bool->bool)
                ((FINITE :(num->bool)->bool)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       (((~) :bool->bool)
                        ((((=) :num->num->bool)
                          ((x' :num->num) (p :num)))
                         ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
               ((((/\) :bool->bool->bool)
                 (((!) :(num->bool)->bool)
                  (\(p :num).
                   ((((==>) :bool->bool->bool)
                     (((~) :bool->bool)
                      ((((=) :num->num->bool)
                        ((x' :num->num) (p :num)))
                       ((NUMERAL :num->num) (_0 :num)))))
                    ((prime :num->bool) (p :num))))))
                ((((=) :num->num->bool)
                  (((nproduct :(num->bool)->(num->num)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(p :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((x' :num->num) (p :num)))
                            ((NUMERAL :num->num) (_0 :num)))))
                         (p :num)))))))
                   (\(p :num).
                    ((((EXP) :num->num->num) (p :num))
                     ((x' :num->num) (p :num)))))) (n :num))))))
            ((((=) :(num->num)->(num->num)->bool) (i :num->num))
             (x' :num->num)))))))))) [3]
    proof
      assume ~((n:num) = 0) [4];
      assume (((!) :(num->bool)->bool)
              (\(m :num).
               ((((==>) :bool->bool->bool)
                 ((((<) :num->num->bool) (m :num)) (n :num)))
                ((((==>) :bool->bool->bool)
                  (((~) :bool->bool)
                   ((((=) :num->num->bool) (m :num))
                    ((NUMERAL :num->num) (_0 :num)))))
                 ((((/\) :bool->bool->bool)
                   (((?) :((num->num)->bool)->bool)
                    (\(i :num->num).
                     ((((/\) :bool->bool->bool)
                       ((FINITE :(num->bool)->bool)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              (((~) :bool->bool)
                               ((((=) :num->num->bool)
                                 ((i :num->num) (p :num)))
                                ((NUMERAL :num->num) (_0 :num)))))
                             (p :num))))))))
                      ((((/\) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(p :num).
                          ((((==>) :bool->bool->bool)
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((i :num->num) (p :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           ((prime :num->bool) (p :num))))))
                       ((((=) :num->num->bool)
                         (((nproduct :(num->bool)->(num->num)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((i :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                (p :num)))))))
                          (\(p :num).
                           ((((EXP) :num->num->num) (p :num))
                            ((i :num->num) (p :num)))))) (m :num)))))))
                  (((!) :((num->num)->bool)->bool)
                   (\(i :num->num).
                    (((!) :((num->num)->bool)->bool)
                     (\(x' :num->num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((FINITE :(num->bool)->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((i :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p :num))))))))
                           ((((/\) :bool->bool->bool)
                             (((!) :(num->bool)->bool)
                              (\(p :num).
                               ((((==>) :bool->bool->bool)
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((i :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                ((prime :num->bool) (p :num))))))
                            ((((=) :num->num->bool)
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((i :num->num) (p :num)))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     (p :num)))))))
                               (\(p :num).
                                ((((EXP) :num->num->num) (p :num))
                                 ((i :num->num) (p :num)))))) (m :num)))))
                         ((((/\) :bool->bool->bool)
                           ((FINITE :(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((x' :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num))))))))
                          ((((/\) :bool->bool->bool)
                            (((!) :(num->bool)->bool)
                             (\(p :num).
                              ((((==>) :bool->bool->bool)
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((x' :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               ((prime :num->bool) (p :num))))))
                           ((((=) :num->num->bool)
                             (((nproduct :(num->bool)->(num->num)->num)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((~) :bool->bool)
                                      ((((=) :num->num->bool)
                                        ((x' :num->num) (p :num)))
                                       ((NUMERAL :num->num) (_0 :num)))))
                                    (p :num)))))))
                              (\(p :num).
                               ((((EXP) :num->num->num) (p :num))
                                ((x' :num->num) (p :num)))))) (m :num))))))
                       ((((=) :(num->num)->(num->num)->bool)
                         (i :num->num)) (x' :num->num)))))))))))) [5];
      ((((==>) :bool->bool->bool)
        ((((=) :num->num->bool) (n :num))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((((/\) :bool->bool->bool)
         (((?) :((num->num)->bool)->bool)
          (\(i :num->num).
           ((((/\) :bool->bool->bool)
             ((FINITE :(num->bool)->bool)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    (((~) :bool->bool)
                     ((((=) :num->num->bool) ((i :num->num) (p :num)))
                      ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(p :num).
                ((((==>) :bool->bool->bool)
                  (((~) :bool->bool)
                   ((((=) :num->num->bool) ((i :num->num) (p :num)))
                    ((NUMERAL :num->num) (_0 :num)))))
                 ((prime :num->bool) (p :num))))))
             ((((=) :num->num->bool)
               (((nproduct :(num->bool)->(num->num)->num)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       (((~) :bool->bool)
                        ((((=) :num->num->bool)
                          ((i :num->num) (p :num)))
                         ((NUMERAL :num->num) (_0 :num))))) (p :num)))))))
                (\(p :num).
                 ((((EXP) :num->num->num) (p :num))
                  ((i :num->num) (p :num)))))) (n :num)))))))
        (((!) :((num->num)->bool)->bool)
         (\(i :num->num).
          (((!) :((num->num)->bool)->bool)
           (\(x' :num->num).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((FINITE :(num->bool)->bool)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(p :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         (((~) :bool->bool)
                          ((((=) :num->num->bool)
                            ((i :num->num) (p :num)))
                           ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
                 ((((/\) :bool->bool->bool)
                   (((!) :(num->bool)->bool)
                    (\(p :num).
                     ((((==>) :bool->bool->bool)
                       (((~) :bool->bool)
                        ((((=) :num->num->bool)
                          ((i :num->num) (p :num)))
                         ((NUMERAL :num->num) (_0 :num)))))
                      ((prime :num->bool) (p :num))))))
                  ((((=) :num->num->bool)
                    (((nproduct :(num->bool)->(num->num)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(p :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((i :num->num) (p :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           (p :num)))))))
                     (\(p :num).
                      ((((EXP) :num->num->num) (p :num))
                       ((i :num->num) (p :num)))))) (n :num)))))
               ((((/\) :bool->bool->bool)
                 ((FINITE :(num->bool)->bool)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(p :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        (((~) :bool->bool)
                         ((((=) :num->num->bool)
                           ((x' :num->num) (p :num)))
                          ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(p :num).
                    ((((==>) :bool->bool->bool)
                      (((~) :bool->bool)
                       ((((=) :num->num->bool)
                         ((x' :num->num) (p :num)))
                        ((NUMERAL :num->num) (_0 :num)))))
                     ((prime :num->bool) (p :num))))))
                 ((((=) :num->num->bool)
                   (((nproduct :(num->bool)->(num->num)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(p :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((x' :num->num) (p :num)))
                             ((NUMERAL :num->num) (_0 :num)))))
                          (p :num)))))))
                    (\(p :num).
                     ((((EXP) :num->num->num) (p :num))
                      ((x' :num->num) (p :num)))))) (n :num))))))
             ((((=) :(num->num)->(num->num)->bool) (i :num->num))
              (x' :num->num))))))))) [6]
      proof
        assume (n:num) = 1 [7];
        (FINITE:(num->bool)->bool)
        {(p:num) | ~((\(n:num). 0) (p:num) = 0)} /\
        (!(p:num).
             ~((\(n:num). 0) (p:num) = 0) ==> (prime:num->bool) (p:num)) /\
        (!(x:num). ~((\(n:num). 0) (x:num) = 0) ==> (x:num) = 1) [8]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [SET_RULE (parse_term "{p | F} = {}"); FINITE_RULES])),5,4,7;
        ?(i:num->num).
            (FINITE:(num->bool)->bool)
            {(p:num) | ~((i:num->num) (p:num) = 0)} /\
            (!(p:num).
                 ~((i:num->num) (p:num) = 0)
                 ==> (prime:num->bool) (p:num)) /\
            (!(x:num). ~((i:num->num) (x:num) = 0) ==> (x:num) = 1) [9]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "\\n:num. 0")),5,4,7,8;
        !(i:num->num) (x':num->num).
            (FINITE:(num->bool)->bool)
            {(p:num) | ~((i:num->num) (p:num) = 0)} /\
            (!(p:num).
                 ~((i:num->num) (p:num) = 0)
                 ==> (prime:num->bool) (p:num)) /\
            (!(x:num). ~((i:num->num) (x:num) = 0) ==> (x:num) = 1) /\
            (FINITE:(num->bool)->bool)
            {(p:num) | ~((x':num->num) (p:num) = 0)} /\
            (!(p:num).
                 ~((x':num->num) (p:num) = 0)
                 ==> (prime:num->bool) (p:num)) /\
            (!(x:num). ~((x':num->num) (x:num) = 0) ==> (x:num) = 1)
            ==> (!(x:num).
                     (i:num->num) (x:num) = (x':num->num) (x:num)) [10]
        proof
          let i x' be num->num;
          (!(x:num). ~((x':num->num) (x:num) = 0) ==> (x:num) = 1)
          ==> (!(p:num).
                   ~((x':num->num) (p:num) = 0)
                   ==> (prime:num->bool) (p:num))
          ==> (FINITE:(num->bool)->bool)
              {(p:num) | ~((x':num->num) (p:num) = 0)}
          ==> (!(x:num). ~((i:num->num) (x:num) = 0) ==> (x:num) = 1)
          ==> (!(p:num).
                   ~((i:num->num) (p:num) = 0)
                   ==> (prime:num->bool) (p:num))
          ==> (FINITE:(num->bool)->bool)
              {(p:num) | ~((i:num->num) (p:num) = 0)}
          ==> (!(x:num). (i:num->num) (x:num) = (x':num->num) (x:num)) [11]
          proof
            assume !(x:num).
                       ~((x':num->num) (x:num) = 0) ==> (x:num) = 1 [12];
            assume !(p:num).
                       ~((x':num->num) (p:num) = 0)
                       ==> (prime:num->bool) (p:num) [13];
            assume (FINITE:(num->bool)->bool)
                   {(p:num) | ~((x':num->num) (p:num) = 0)} [14];
            assume !(x:num).
                       ~((i:num->num) (x:num) = 0) ==> (x:num) = 1 [15];
            assume !(p:num).
                       ~((i:num->num) (p:num) = 0)
                       ==> (prime:num->bool) (p:num) [16];
            assume (FINITE:(num->bool)->bool)
                   {(p:num) | ~((i:num->num) (p:num) = 0)} [17];
            !(q:num). (i:num->num) (q:num) = (x':num->num) (q:num) [18]
            proof
              let q be num;
              (q:num) = 1
              ==> (i:num->num) (q:num) = (x':num->num) (q:num) [19]
              proof
                assume (q:num) = 1 [20];
                (i:num->num) 1 = (x':num->num) 1 [21]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_1]),5,4,7,17,16,15,14,13,12,20;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,7,17,16,15,14,13,12,20,21;
              ~((q:num) = 1)
              ==> (i:num->num) (q:num) = (x':num->num) (q:num) [22]
              proof
                assume ~((q:num) = 1) [23];
                (i:num->num) (q:num) = (x':num->num) (q:num) [24]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_1]),5,4,7,17,16,15,14,13,12,23;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,7,17,16,15,14,13,12,23,24;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "q = 1")),5,4,7,17,16,15,14,13,12,19,22;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:num")),5,4,7,17,16,15,14,13,12,18;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,4,7,11;
        ((((/\) :bool->bool->bool)
          (((?) :((num->num)->bool)->bool)
           (\(i :num->num).
            ((((/\) :bool->bool->bool)
              ((FINITE :(num->bool)->bool)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     (((~) :bool->bool)
                      ((((=) :num->num->bool) ((i :num->num) (p :num)))
                       ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
             ((((/\) :bool->bool->bool)
               (((!) :(num->bool)->bool)
                (\(p :num).
                 ((((==>) :bool->bool->bool)
                   (((~) :bool->bool)
                    ((((=) :num->num->bool) ((i :num->num) (p :num)))
                     ((NUMERAL :num->num) (_0 :num)))))
                  ((prime :num->bool) (p :num))))))
              (((!) :(num->bool)->bool)
               (\(x :num).
                ((((==>) :bool->bool->bool)
                  (((~) :bool->bool)
                   ((((=) :num->num->bool) ((i :num->num) (x :num)))
                    ((NUMERAL :num->num) (_0 :num)))))
                 ((((=) :num->num->bool) (x :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
         (((!) :((num->num)->bool)->bool)
          (\(i :num->num).
           (((!) :((num->num)->bool)->bool)
            (\(x' :num->num).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((FINITE :(num->bool)->bool)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(p :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        (((~) :bool->bool)
                         ((((=) :num->num->bool)
                           ((i :num->num) (p :num)))
                          ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(p :num).
                    ((((==>) :bool->bool->bool)
                      (((~) :bool->bool)
                       ((((=) :num->num->bool)
                         ((i :num->num) (p :num)))
                        ((NUMERAL :num->num) (_0 :num)))))
                     ((prime :num->bool) (p :num))))))
                 ((((/\) :bool->bool->bool)
                   (((!) :(num->bool)->bool)
                    (\(x :num).
                     ((((==>) :bool->bool->bool)
                       (((~) :bool->bool)
                        ((((=) :num->num->bool)
                          ((i :num->num) (x :num)))
                         ((NUMERAL :num->num) (_0 :num)))))
                      ((((=) :num->num->bool) (x :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))))
                  ((((/\) :bool->bool->bool)
                    ((FINITE :(num->bool)->bool)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(p :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((x' :num->num) (p :num)))
                             ((NUMERAL :num->num) (_0 :num)))))
                          (p :num))))))))
                   ((((/\) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(p :num).
                       ((((==>) :bool->bool->bool)
                         (((~) :bool->bool)
                          ((((=) :num->num->bool)
                            ((x' :num->num) (p :num)))
                           ((NUMERAL :num->num) (_0 :num)))))
                        ((prime :num->bool) (p :num))))))
                    (((!) :(num->bool)->bool)
                     (\(x :num).
                      ((((==>) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((=) :num->num->bool)
                           ((x' :num->num) (x :num)))
                          ((NUMERAL :num->num) (_0 :num)))))
                       ((((=) :num->num->bool) (x :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))))))))))
              (((!) :(num->bool)->bool)
               (\(x :num).
                ((((=) :num->num->bool) ((i :num->num) (x :num)))
                 ((x' :num->num) (x :num))))))))))) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,7,9,10;
        (((~) :bool->bool)
         ((((==>) :bool->bool->bool)
           (((?) :((num->num)->bool)->bool)
            (\(i :num->num).
             (((~) :bool->bool)
              ((((==>) :bool->bool->bool)
                ((FINITE :(num->bool)->bool)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       (((~) :bool->bool)
                        ((((=) :num->num->bool)
                          ((i :num->num) (p :num)))
                         ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
               ((((==>) :bool->bool->bool)
                 (((!) :(num->bool)->bool)
                  (\(p :num).
                   ((((==>) :bool->bool->bool)
                     (((~) :bool->bool)
                      ((((=) :num->num->bool) ((i :num->num) (p :num)))
                       ((NUMERAL :num->num) (_0 :num)))))
                    ((prime :num->bool) (p :num))))))
                (((~) :bool->bool)
                 (((!) :(num->bool)->bool)
                  (\(x :num).
                   ((((==>) :bool->bool->bool)
                     (((~) :bool->bool)
                      ((((=) :num->num->bool) ((i :num->num) (x :num)))
                       ((NUMERAL :num->num) (_0 :num)))))
                    ((((=) :num->num->bool) (x :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))))))))
          (((~) :bool->bool)
           (((!) :((num->num)->bool)->bool)
            (\(i :num->num).
             (((!) :((num->num)->bool)->bool)
              (\(x' :num->num).
               ((((==>) :bool->bool->bool)
                 (((~) :bool->bool)
                  ((((==>) :bool->bool->bool)
                    (((~) :bool->bool)
                     ((((==>) :bool->bool->bool)
                       ((FINITE :(num->bool)->bool)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              (((~) :bool->bool)
                               ((((=) :num->num->bool)
                                 ((i :num->num) (p :num)))
                                ((NUMERAL :num->num) (_0 :num)))))
                             (p :num))))))))
                      ((((==>) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(p :num).
                          ((((==>) :bool->bool->bool)
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((i :num->num) (p :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           ((prime :num->bool) (p :num))))))
                       (((~) :bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          ((((==>) :bool->bool->bool)
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((i :num->num) (x :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           ((((=) :num->num->bool) (x :num))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num))))))))))))
                   ((((==>) :bool->bool->bool)
                     ((FINITE :(num->bool)->bool)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(p :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((x' :num->num) (p :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           (p :num))))))))
                    ((((==>) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(p :num).
                        ((((==>) :bool->bool->bool)
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((x' :num->num) (p :num)))
                            ((NUMERAL :num->num) (_0 :num)))))
                         ((prime :num->bool) (p :num))))))
                     (((~) :bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((==>) :bool->bool->bool)
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((x' :num->num) (x :num)))
                            ((NUMERAL :num->num) (_0 :num)))))
                         ((((=) :num->num->bool) (x :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))))))))
                ((((=) :(num->num)->(num->num)->bool) (i :num->num))
                 (x' :num->num)))))))))) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; NOT_IMP; GSYM CONJ_ASSOC]),5,4,7,25;
        (((~) :bool->bool)
         ((((==>) :bool->bool->bool)
           (((?) :((num->num)->bool)->bool)
            (\(i :num->num).
             (((~) :bool->bool)
              ((((==>) :bool->bool->bool)
                ((FINITE :(num->bool)->bool)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       (((~) :bool->bool)
                        ((((=) :num->num->bool)
                          ((i :num->num) (p :num)))
                         ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
               ((((==>) :bool->bool->bool)
                 (((!) :(num->bool)->bool)
                  (\(p :num).
                   ((((==>) :bool->bool->bool)
                     (((~) :bool->bool)
                      ((((=) :num->num->bool) ((i :num->num) (p :num)))
                       ((NUMERAL :num->num) (_0 :num)))))
                    ((prime :num->bool) (p :num))))))
                (((~) :bool->bool)
                 ((((=) :num->num->bool)
                   (((nproduct :(num->bool)->(num->num)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(p :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((i :num->num) (p :num)))
                             ((NUMERAL :num->num) (_0 :num)))))
                          (p :num)))))))
                    (\(p :num).
                     ((((EXP) :num->num->num) (p :num))
                      ((i :num->num) (p :num))))))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
          (((~) :bool->bool)
           (((!) :((num->num)->bool)->bool)
            (\(i :num->num).
             (((!) :((num->num)->bool)->bool)
              (\(x' :num->num).
               ((((==>) :bool->bool->bool)
                 (((~) :bool->bool)
                  ((((==>) :bool->bool->bool)
                    (((~) :bool->bool)
                     ((((==>) :bool->bool->bool)
                       ((FINITE :(num->bool)->bool)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              (((~) :bool->bool)
                               ((((=) :num->num->bool)
                                 ((i :num->num) (p :num)))
                                ((NUMERAL :num->num) (_0 :num)))))
                             (p :num))))))))
                      ((((==>) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(p :num).
                          ((((==>) :bool->bool->bool)
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((i :num->num) (p :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           ((prime :num->bool) (p :num))))))
                       (((~) :bool->bool)
                        ((((=) :num->num->bool)
                          (((nproduct :(num->bool)->(num->num)->num)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((i :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num)))))))
                           (\(p :num).
                            ((((EXP) :num->num->num) (p :num))
                             ((i :num->num) (p :num))))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))))
                   ((((==>) :bool->bool->bool)
                     ((FINITE :(num->bool)->bool)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(p :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((x' :num->num) (p :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           (p :num))))))))
                    ((((==>) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(p :num).
                        ((((==>) :bool->bool->bool)
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((x' :num->num) (p :num)))
                            ((NUMERAL :num->num) (_0 :num)))))
                         ((prime :num->bool) (p :num))))))
                     (((~) :bool->bool)
                      ((((=) :num->num->bool)
                        (((nproduct :(num->bool)->(num->num)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(p :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((x' :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               (p :num)))))))
                         (\(p :num).
                          ((((EXP) :num->num->num) (p :num))
                           ((x' :num->num) (p :num))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))))))
                ((((=) :(num->num)->(num->num)->bool) (i :num->num))
                 (x' :num->num)))))))))) [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [NPRODUCT_EQ_1_EQ; EXP_EQ_1; IN_ELIM_THM]),5,4,7,26;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [TAUT (parse_term "a /\\ b <=> ~(a ==> ~b)")]),5,4,7,27;
      ((((==>) :bool->bool->bool)
        (((~) :bool->bool)
         ((((=) :num->num->bool) (n :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((((/\) :bool->bool->bool)
         (((?) :((num->num)->bool)->bool)
          (\(i :num->num).
           ((((/\) :bool->bool->bool)
             ((FINITE :(num->bool)->bool)
              ((GSPEC :(num->bool)->num->bool)
               (\(v :num).
                (((?) :(num->bool)->bool)
                 (\(p :num).
                  ((((SETSPEC :num->bool->num->bool) (v :num))
                    (((~) :bool->bool)
                     ((((=) :num->num->bool) ((i :num->num) (p :num)))
                      ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
            ((((/\) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(p :num).
                ((((==>) :bool->bool->bool)
                  (((~) :bool->bool)
                   ((((=) :num->num->bool) ((i :num->num) (p :num)))
                    ((NUMERAL :num->num) (_0 :num)))))
                 ((prime :num->bool) (p :num))))))
             ((((=) :num->num->bool)
               (((nproduct :(num->bool)->(num->num)->num)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       (((~) :bool->bool)
                        ((((=) :num->num->bool)
                          ((i :num->num) (p :num)))
                         ((NUMERAL :num->num) (_0 :num))))) (p :num)))))))
                (\(p :num).
                 ((((EXP) :num->num->num) (p :num))
                  ((i :num->num) (p :num)))))) (n :num)))))))
        (((!) :((num->num)->bool)->bool)
         (\(i :num->num).
          (((!) :((num->num)->bool)->bool)
           (\(x' :num->num).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((FINITE :(num->bool)->bool)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(p :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         (((~) :bool->bool)
                          ((((=) :num->num->bool)
                            ((i :num->num) (p :num)))
                           ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
                 ((((/\) :bool->bool->bool)
                   (((!) :(num->bool)->bool)
                    (\(p :num).
                     ((((==>) :bool->bool->bool)
                       (((~) :bool->bool)
                        ((((=) :num->num->bool)
                          ((i :num->num) (p :num)))
                         ((NUMERAL :num->num) (_0 :num)))))
                      ((prime :num->bool) (p :num))))))
                  ((((=) :num->num->bool)
                    (((nproduct :(num->bool)->(num->num)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(p :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((i :num->num) (p :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           (p :num)))))))
                     (\(p :num).
                      ((((EXP) :num->num->num) (p :num))
                       ((i :num->num) (p :num)))))) (n :num)))))
               ((((/\) :bool->bool->bool)
                 ((FINITE :(num->bool)->bool)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(p :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        (((~) :bool->bool)
                         ((((=) :num->num->bool)
                           ((x' :num->num) (p :num)))
                          ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(p :num).
                    ((((==>) :bool->bool->bool)
                      (((~) :bool->bool)
                       ((((=) :num->num->bool)
                         ((x' :num->num) (p :num)))
                        ((NUMERAL :num->num) (_0 :num)))))
                     ((prime :num->bool) (p :num))))))
                 ((((=) :num->num->bool)
                   (((nproduct :(num->bool)->(num->num)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(p :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((x' :num->num) (p :num)))
                             ((NUMERAL :num->num) (_0 :num)))))
                          (p :num)))))))
                    (\(p :num).
                     ((((EXP) :num->num->num) (p :num))
                      ((x' :num->num) (p :num)))))) (n :num))))))
             ((((=) :(num->num)->(num->num)->bool) (i :num->num))
              (x' :num->num))))))))) [28]
      proof
        assume ~((n:num) = 1) [29];
        (((!) :(num->bool)->bool)
         (\(p :num).
          (((!) :(num->bool)->bool)
           (\(m :num).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
               ((((=) :num->num->bool) (n :num))
                ((((*) :num->num->num) (p :num)) (m :num)))))
             ((((/\) :bool->bool->bool)
               (((?) :((num->num)->bool)->bool)
                (\(i :num->num).
                 ((((/\) :bool->bool->bool)
                   ((FINITE :(num->bool)->bool)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(p :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((i :num->num) (p :num)))
                            ((NUMERAL :num->num) (_0 :num)))))
                         (p :num))))))))
                  ((((/\) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(p :num).
                      ((((==>) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((=) :num->num->bool)
                           ((i :num->num) (p :num)))
                          ((NUMERAL :num->num) (_0 :num)))))
                       ((prime :num->bool) (p :num))))))
                   ((((=) :num->num->bool)
                     (((nproduct :(num->bool)->(num->num)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(p :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             (((~) :bool->bool)
                              ((((=) :num->num->bool)
                                ((i :num->num) (p :num)))
                               ((NUMERAL :num->num) (_0 :num)))))
                            (p :num)))))))
                      (\(p :num).
                       ((((EXP) :num->num->num) (p :num))
                        ((i :num->num) (p :num)))))) (n :num)))))))
              (((!) :((num->num)->bool)->bool)
               (\(i :num->num).
                (((!) :((num->num)->bool)->bool)
                 (\(x' :num->num).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((FINITE :(num->bool)->bool)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(p :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((i :num->num) (p :num)))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              (p :num))))))))
                       ((((/\) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(p :num).
                           ((((==>) :bool->bool->bool)
                             (((~) :bool->bool)
                              ((((=) :num->num->bool)
                                ((i :num->num) (p :num)))
                               ((NUMERAL :num->num) (_0 :num)))))
                            ((prime :num->bool) (p :num))))))
                        ((((=) :num->num->bool)
                          (((nproduct :(num->bool)->(num->num)->num)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((i :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num)))))))
                           (\(p :num).
                            ((((EXP) :num->num->num) (p :num))
                             ((i :num->num) (p :num)))))) (n :num)))))
                     ((((/\) :bool->bool->bool)
                       ((FINITE :(num->bool)->bool)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              (((~) :bool->bool)
                               ((((=) :num->num->bool)
                                 ((x' :num->num) (p :num)))
                                ((NUMERAL :num->num) (_0 :num)))))
                             (p :num))))))))
                      ((((/\) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(p :num).
                          ((((==>) :bool->bool->bool)
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((x' :num->num) (p :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           ((prime :num->bool) (p :num))))))
                       ((((=) :num->num->bool)
                         (((nproduct :(num->bool)->(num->num)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((x' :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                (p :num)))))))
                          (\(p :num).
                           ((((EXP) :num->num->num) (p :num))
                            ((x' :num->num) (p :num)))))) (n :num))))))
                   ((((=) :(num->num)->(num->num)->bool) (i :num->num))
                    (x' :num->num))))))))))))) [30]
        proof
          let p m be num;
          ((((==>) :bool->bool->bool) ((prime :num->bool) (p :num)))
           ((((==>) :bool->bool->bool)
             (((~) :bool->bool)
              ((((=) :num->num->bool)
                ((((*) :num->num->num) (p :num)) (m :num)))
               ((NUMERAL :num->num) (_0 :num)))))
            ((((==>) :bool->bool->bool)
              (((!) :(num->bool)->bool)
               (\(m' :num).
                ((((==>) :bool->bool->bool)
                  ((((<) :num->num->bool) (m' :num))
                   ((((*) :num->num->num) (p :num)) (m :num))))
                 ((((==>) :bool->bool->bool)
                   (((~) :bool->bool)
                    ((((=) :num->num->bool) (m' :num))
                     ((NUMERAL :num->num) (_0 :num)))))
                  ((((/\) :bool->bool->bool)
                    (((?) :((num->num)->bool)->bool)
                     (\(i :num->num).
                      ((((/\) :bool->bool->bool)
                        ((FINITE :(num->bool)->bool)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(p :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((i :num->num) (p :num)))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              (p :num))))))))
                       ((((/\) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(p :num).
                           ((((==>) :bool->bool->bool)
                             (((~) :bool->bool)
                              ((((=) :num->num->bool)
                                ((i :num->num) (p :num)))
                               ((NUMERAL :num->num) (_0 :num)))))
                            ((prime :num->bool) (p :num))))))
                        ((((=) :num->num->bool)
                          (((nproduct :(num->bool)->(num->num)->num)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((i :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num)))))))
                           (\(p :num).
                            ((((EXP) :num->num->num) (p :num))
                             ((i :num->num) (p :num)))))) (m' :num)))))))
                   (((!) :((num->num)->bool)->bool)
                    (\(i :num->num).
                     (((!) :((num->num)->bool)->bool)
                      (\(x' :num->num).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             ((FINITE :(num->bool)->bool)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    (((~) :bool->bool)
                                     ((((=) :num->num->bool)
                                       ((i :num->num) (p :num)))
                                      ((NUMERAL :num->num) (_0 :num)))))
                                   (p :num))))))))
                            ((((/\) :bool->bool->bool)
                              (((!) :(num->bool)->bool)
                               (\(p :num).
                                ((((==>) :bool->bool->bool)
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((i :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 ((prime :num->bool) (p :num))))))
                             ((((=) :num->num->bool)
                               (((nproduct :(num->bool)->(num->num)->num)
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       (((~) :bool->bool)
                                        ((((=) :num->num->bool)
                                          ((i :num->num) (p :num)))
                                         ((NUMERAL :num->num)
                                          (_0 :num))))) (p :num)))))))
                                (\(p :num).
                                 ((((EXP) :num->num->num) (p :num))
                                  ((i :num->num) (p :num))))))
                              (m' :num)))))
                          ((((/\) :bool->bool->bool)
                            ((FINITE :(num->bool)->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((x' :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p :num))))))))
                           ((((/\) :bool->bool->bool)
                             (((!) :(num->bool)->bool)
                              (\(p :num).
                               ((((==>) :bool->bool->bool)
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((x' :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                ((prime :num->bool) (p :num))))))
                            ((((=) :num->num->bool)
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((x' :num->num) (p :num)))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     (p :num)))))))
                               (\(p :num).
                                ((((EXP) :num->num->num) (p :num))
                                 ((x' :num->num) (p :num))))))
                             (m' :num))))))
                        ((((=) :(num->num)->(num->num)->bool)
                          (i :num->num)) (x' :num->num)))))))))))))
             ((((/\) :bool->bool->bool)
               (((?) :((num->num)->bool)->bool)
                (\(i :num->num).
                 ((((/\) :bool->bool->bool)
                   ((FINITE :(num->bool)->bool)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(p :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((i :num->num) (p :num)))
                            ((NUMERAL :num->num) (_0 :num)))))
                         (p :num))))))))
                  ((((/\) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(p :num).
                      ((((==>) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((=) :num->num->bool)
                           ((i :num->num) (p :num)))
                          ((NUMERAL :num->num) (_0 :num)))))
                       ((prime :num->bool) (p :num))))))
                   ((((=) :num->num->bool)
                     (((nproduct :(num->bool)->(num->num)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(p :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             (((~) :bool->bool)
                              ((((=) :num->num->bool)
                                ((i :num->num) (p :num)))
                               ((NUMERAL :num->num) (_0 :num)))))
                            (p :num)))))))
                      (\(p :num).
                       ((((EXP) :num->num->num) (p :num))
                        ((i :num->num) (p :num))))))
                    ((((*) :num->num->num) (p :num)) (m :num))))))))
              (((!) :((num->num)->bool)->bool)
               (\(i :num->num).
                (((!) :((num->num)->bool)->bool)
                 (\(x' :num->num).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((FINITE :(num->bool)->bool)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(p :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((i :num->num) (p :num)))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              (p :num))))))))
                       ((((/\) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(p :num).
                           ((((==>) :bool->bool->bool)
                             (((~) :bool->bool)
                              ((((=) :num->num->bool)
                                ((i :num->num) (p :num)))
                               ((NUMERAL :num->num) (_0 :num)))))
                            ((prime :num->bool) (p :num))))))
                        ((((=) :num->num->bool)
                          (((nproduct :(num->bool)->(num->num)->num)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((i :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num)))))))
                           (\(p :num).
                            ((((EXP) :num->num->num) (p :num))
                             ((i :num->num) (p :num))))))
                         ((((*) :num->num->num) (p :num)) (m :num))))))
                     ((((/\) :bool->bool->bool)
                       ((FINITE :(num->bool)->bool)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              (((~) :bool->bool)
                               ((((=) :num->num->bool)
                                 ((x' :num->num) (p :num)))
                                ((NUMERAL :num->num) (_0 :num)))))
                             (p :num))))))))
                      ((((/\) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(p :num).
                          ((((==>) :bool->bool->bool)
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((x' :num->num) (p :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           ((prime :num->bool) (p :num))))))
                       ((((=) :num->num->bool)
                         (((nproduct :(num->bool)->(num->num)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((x' :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                (p :num)))))))
                          (\(p :num).
                           ((((EXP) :num->num->num) (p :num))
                            ((x' :num->num) (p :num))))))
                        ((((*) :num->num->num) (p :num)) (m :num)))))))
                   ((((=) :(num->num)->(num->num)->bool) (i :num->num))
                    (x' :num->num))))))))))) [31]
          proof
            assume (prime:num->bool) (p:num) [32];
            assume ~((p:num) * (m:num) = 0) [33];
            assume (((!) :(num->bool)->bool)
                    (\(m' :num).
                     ((((==>) :bool->bool->bool)
                       ((((<) :num->num->bool) (m' :num))
                        ((((*) :num->num->num) (p :num)) (m :num))))
                      ((((==>) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((=) :num->num->bool) (m' :num))
                          ((NUMERAL :num->num) (_0 :num)))))
                       ((((/\) :bool->bool->bool)
                         (((?) :((num->num)->bool)->bool)
                          (\(i :num->num).
                           ((((/\) :bool->bool->bool)
                             ((FINITE :(num->bool)->bool)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    (((~) :bool->bool)
                                     ((((=) :num->num->bool)
                                       ((i :num->num) (p :num)))
                                      ((NUMERAL :num->num) (_0 :num)))))
                                   (p :num))))))))
                            ((((/\) :bool->bool->bool)
                              (((!) :(num->bool)->bool)
                               (\(p :num).
                                ((((==>) :bool->bool->bool)
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((i :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 ((prime :num->bool) (p :num))))))
                             ((((=) :num->num->bool)
                               (((nproduct :(num->bool)->(num->num)->num)
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       (((~) :bool->bool)
                                        ((((=) :num->num->bool)
                                          ((i :num->num) (p :num)))
                                         ((NUMERAL :num->num)
                                          (_0 :num))))) (p :num)))))))
                                (\(p :num).
                                 ((((EXP) :num->num->num) (p :num))
                                  ((i :num->num) (p :num))))))
                              (m' :num)))))))
                        (((!) :((num->num)->bool)->bool)
                         (\(i :num->num).
                          (((!) :((num->num)->bool)->bool)
                           (\(x' :num->num).
                            ((((==>) :bool->bool->bool)
                              ((((/\) :bool->bool->bool)
                                ((((/\) :bool->bool->bool)
                                  ((FINITE :(num->bool)->bool)
                                   ((GSPEC :(num->bool)->num->bool)
                                    (\(v :num).
                                     (((?) :(num->bool)->bool)
                                      (\(p :num).
                                       ((((SETSPEC :num->bool->num->bool)
                                          (v :num))
                                         (((~) :bool->bool)
                                          ((((=) :num->num->bool)
                                            ((i :num->num) (p :num)))
                                           ((NUMERAL :num->num)
                                            (_0 :num))))) (p :num))))))))
                                 ((((/\) :bool->bool->bool)
                                   (((!) :(num->bool)->bool)
                                    (\(p :num).
                                     ((((==>) :bool->bool->bool)
                                       (((~) :bool->bool)
                                        ((((=) :num->num->bool)
                                          ((i :num->num) (p :num)))
                                         ((NUMERAL :num->num)
                                          (_0 :num)))))
                                      ((prime :num->bool) (p :num))))))
                                  ((((=) :num->num->bool)
                                    (((nproduct :(num->bool)->(num->num)->num)
                                      ((GSPEC :(num->bool)->num->bool)
                                       (\(v :num).
                                        (((?) :(num->bool)->bool)
                                         (\(p :num).
                                          ((((SETSPEC :num->bool->num->bool)
                                             (v :num))
                                            (((~) :bool->bool)
                                             ((((=) :num->num->bool)
                                               ((i :num->num) (p :num)))
                                              ((NUMERAL :num->num)
                                               (_0 :num))))) (p :num)))))))
                                     (\(p :num).
                                      ((((EXP) :num->num->num)
                                        (p :num))
                                       ((i :num->num) (p :num))))))
                                   (m' :num)))))
                               ((((/\) :bool->bool->bool)
                                 ((FINITE :(num->bool)->bool)
                                  ((GSPEC :(num->bool)->num->bool)
                                   (\(v :num).
                                    (((?) :(num->bool)->bool)
                                     (\(p :num).
                                      ((((SETSPEC :num->bool->num->bool)
                                         (v :num))
                                        (((~) :bool->bool)
                                         ((((=) :num->num->bool)
                                           ((x' :num->num) (p :num)))
                                          ((NUMERAL :num->num)
                                           (_0 :num))))) (p :num))))))))
                                ((((/\) :bool->bool->bool)
                                  (((!) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((==>) :bool->bool->bool)
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((x' :num->num) (p :num)))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     ((prime :num->bool) (p :num))))))
                                 ((((=) :num->num->bool)
                                   (((nproduct :(num->bool)->(num->num)->num)
                                     ((GSPEC :(num->bool)->num->bool)
                                      (\(v :num).
                                       (((?) :(num->bool)->bool)
                                        (\(p :num).
                                         ((((SETSPEC :num->bool->num->bool)
                                            (v :num))
                                           (((~) :bool->bool)
                                            ((((=) :num->num->bool)
                                              ((x' :num->num) (p :num)))
                                             ((NUMERAL :num->num)
                                              (_0 :num))))) (p :num)))))))
                                    (\(p :num).
                                     ((((EXP) :num->num->num) (p :num))
                                      ((x' :num->num) (p :num))))))
                                  (m' :num))))))
                             ((((=) :(num->num)->(num->num)->bool)
                               (i :num->num)) (x' :num->num)))))))))))) [34];
            (m:num) < (p:num) * (m:num) [35]
              by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [PRIME_FACTOR_LT]),33,32;
            ((((==>) :bool->bool->bool) ((prime :num->bool) (p :num)))
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) (p :num))
                   ((NUMERAL :num->num) (_0 :num)))))
                (((~) :bool->bool)
                 ((((=) :num->num->bool) (m :num))
                  ((NUMERAL :num->num) (_0 :num))))))
              ((((==>) :bool->bool->bool)
                ((((==>) :bool->bool->bool)
                  (((~) :bool->bool)
                   ((((=) :num->num->bool) (m :num))
                    ((NUMERAL :num->num) (_0 :num)))))
                 ((((/\) :bool->bool->bool)
                   (((?) :((num->num)->bool)->bool)
                    (\(i :num->num).
                     ((((/\) :bool->bool->bool)
                       ((FINITE :(num->bool)->bool)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              (((~) :bool->bool)
                               ((((=) :num->num->bool)
                                 ((i :num->num) (p :num)))
                                ((NUMERAL :num->num) (_0 :num)))))
                             (p :num))))))))
                      ((((/\) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(p :num).
                          ((((==>) :bool->bool->bool)
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((i :num->num) (p :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           ((prime :num->bool) (p :num))))))
                       ((((=) :num->num->bool)
                         (((nproduct :(num->bool)->(num->num)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((i :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                (p :num)))))))
                          (\(p :num).
                           ((((EXP) :num->num->num) (p :num))
                            ((i :num->num) (p :num)))))) (m :num)))))))
                  (((!) :((num->num)->bool)->bool)
                   (\(i :num->num).
                    (((!) :((num->num)->bool)->bool)
                     (\(x' :num->num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((FINITE :(num->bool)->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((i :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p :num))))))))
                           ((((/\) :bool->bool->bool)
                             (((!) :(num->bool)->bool)
                              (\(p :num).
                               ((((==>) :bool->bool->bool)
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((i :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                ((prime :num->bool) (p :num))))))
                            ((((=) :num->num->bool)
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((i :num->num) (p :num)))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     (p :num)))))))
                               (\(p :num).
                                ((((EXP) :num->num->num) (p :num))
                                 ((i :num->num) (p :num)))))) (m :num)))))
                         ((((/\) :bool->bool->bool)
                           ((FINITE :(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((x' :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num))))))))
                          ((((/\) :bool->bool->bool)
                            (((!) :(num->bool)->bool)
                             (\(p :num).
                              ((((==>) :bool->bool->bool)
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((x' :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               ((prime :num->bool) (p :num))))))
                           ((((=) :num->num->bool)
                             (((nproduct :(num->bool)->(num->num)->num)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((~) :bool->bool)
                                      ((((=) :num->num->bool)
                                        ((x' :num->num) (p :num)))
                                       ((NUMERAL :num->num) (_0 :num)))))
                                    (p :num)))))))
                              (\(p :num).
                               ((((EXP) :num->num->num) (p :num))
                                ((x' :num->num) (p :num)))))) (m :num))))))
                       ((((=) :(num->num)->(num->num)->bool)
                         (i :num->num)) (x' :num->num))))))))))
               ((((/\) :bool->bool->bool)
                 (((?) :((num->num)->bool)->bool)
                  (\(i :num->num).
                   ((((/\) :bool->bool->bool)
                     ((FINITE :(num->bool)->bool)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(p :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((i :num->num) (p :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           (p :num))))))))
                    ((((/\) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(p :num).
                        ((((==>) :bool->bool->bool)
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((i :num->num) (p :num)))
                            ((NUMERAL :num->num) (_0 :num)))))
                         ((prime :num->bool) (p :num))))))
                     ((((=) :num->num->bool)
                       (((nproduct :(num->bool)->(num->num)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(p :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((i :num->num) (p :num)))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              (p :num)))))))
                        (\(p :num).
                         ((((EXP) :num->num->num) (p :num))
                          ((i :num->num) (p :num))))))
                      ((((*) :num->num->num) (p :num)) (m :num))))))))
                (((!) :((num->num)->bool)->bool)
                 (\(i :num->num).
                  (((!) :((num->num)->bool)->bool)
                   (\(x' :num->num).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((FINITE :(num->bool)->bool)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((i :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                (p :num))))))))
                         ((((/\) :bool->bool->bool)
                           (((!) :(num->bool)->bool)
                            (\(p :num).
                             ((((==>) :bool->bool->bool)
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((i :num->num) (p :num)))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              ((prime :num->bool) (p :num))))))
                          ((((=) :num->num->bool)
                            (((nproduct :(num->bool)->(num->num)->num)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    (((~) :bool->bool)
                                     ((((=) :num->num->bool)
                                       ((i :num->num) (p :num)))
                                      ((NUMERAL :num->num) (_0 :num)))))
                                   (p :num)))))))
                             (\(p :num).
                              ((((EXP) :num->num->num) (p :num))
                               ((i :num->num) (p :num))))))
                           ((((*) :num->num->num) (p :num)) (m :num))))))
                       ((((/\) :bool->bool->bool)
                         ((FINITE :(num->bool)->bool)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(p :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((x' :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               (p :num))))))))
                        ((((/\) :bool->bool->bool)
                          (((!) :(num->bool)->bool)
                           (\(p :num).
                            ((((==>) :bool->bool->bool)
                              (((~) :bool->bool)
                               ((((=) :num->num->bool)
                                 ((x' :num->num) (p :num)))
                                ((NUMERAL :num->num) (_0 :num)))))
                             ((prime :num->bool) (p :num))))))
                         ((((=) :num->num->bool)
                           (((nproduct :(num->bool)->(num->num)->num)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((x' :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p :num)))))))
                            (\(p :num).
                             ((((EXP) :num->num->num) (p :num))
                              ((x' :num->num) (p :num))))))
                          ((((*) :num->num->num) (p :num)) (m :num)))))))
                     ((((=) :(num->num)->(num->num)->bool)
                       (i :num->num)) (x' :num->num))))))))))) [36]
            proof
              assume (prime:num->bool) (p:num) [37];
              assume ~((p:num) = 0) /\ ~((m:num) = 0) [38];
              ((((==>) :bool->bool->bool)
                (((~) :bool->bool)
                 ((((=) :num->num->bool) (m :num))
                  ((NUMERAL :num->num) (_0 :num)))))
               ((((==>) :bool->bool->bool)
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) (p :num))
                   ((NUMERAL :num->num) (_0 :num)))))
                ((((==>) :bool->bool->bool)
                  ((((==>) :bool->bool->bool)
                    (((~) :bool->bool)
                     ((((=) :num->num->bool) (m :num))
                      ((NUMERAL :num->num) (_0 :num)))))
                   ((((/\) :bool->bool->bool)
                     (((?) :((num->num)->bool)->bool)
                      (\(i :num->num).
                       ((((/\) :bool->bool->bool)
                         ((FINITE :(num->bool)->bool)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(p :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((i :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               (p :num))))))))
                        ((((/\) :bool->bool->bool)
                          (((!) :(num->bool)->bool)
                           (\(p :num).
                            ((((==>) :bool->bool->bool)
                              (((~) :bool->bool)
                               ((((=) :num->num->bool)
                                 ((i :num->num) (p :num)))
                                ((NUMERAL :num->num) (_0 :num)))))
                             ((prime :num->bool) (p :num))))))
                         ((((=) :num->num->bool)
                           (((nproduct :(num->bool)->(num->num)->num)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((i :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p :num)))))))
                            (\(p :num).
                             ((((EXP) :num->num->num) (p :num))
                              ((i :num->num) (p :num)))))) (m :num)))))))
                    (((!) :((num->num)->bool)->bool)
                     (\(i :num->num).
                      (((!) :((num->num)->bool)->bool)
                       (\(x' :num->num).
                        ((((==>) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((FINITE :(num->bool)->bool)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((~) :bool->bool)
                                      ((((=) :num->num->bool)
                                        ((i :num->num) (p :num)))
                                       ((NUMERAL :num->num) (_0 :num)))))
                                    (p :num))))))))
                             ((((/\) :bool->bool->bool)
                               (((!) :(num->bool)->bool)
                                (\(p :num).
                                 ((((==>) :bool->bool->bool)
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((i :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  ((prime :num->bool) (p :num))))))
                              ((((=) :num->num->bool)
                                (((nproduct :(num->bool)->(num->num)->num)
                                  ((GSPEC :(num->bool)->num->bool)
                                   (\(v :num).
                                    (((?) :(num->bool)->bool)
                                     (\(p :num).
                                      ((((SETSPEC :num->bool->num->bool)
                                         (v :num))
                                        (((~) :bool->bool)
                                         ((((=) :num->num->bool)
                                           ((i :num->num) (p :num)))
                                          ((NUMERAL :num->num)
                                           (_0 :num))))) (p :num)))))))
                                 (\(p :num).
                                  ((((EXP) :num->num->num) (p :num))
                                   ((i :num->num) (p :num))))))
                               (m :num)))))
                           ((((/\) :bool->bool->bool)
                             ((FINITE :(num->bool)->bool)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    (((~) :bool->bool)
                                     ((((=) :num->num->bool)
                                       ((x' :num->num) (p :num)))
                                      ((NUMERAL :num->num) (_0 :num)))))
                                   (p :num))))))))
                            ((((/\) :bool->bool->bool)
                              (((!) :(num->bool)->bool)
                               (\(p :num).
                                ((((==>) :bool->bool->bool)
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((x' :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 ((prime :num->bool) (p :num))))))
                             ((((=) :num->num->bool)
                               (((nproduct :(num->bool)->(num->num)->num)
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       (((~) :bool->bool)
                                        ((((=) :num->num->bool)
                                          ((x' :num->num) (p :num)))
                                         ((NUMERAL :num->num)
                                          (_0 :num))))) (p :num)))))))
                                (\(p :num).
                                 ((((EXP) :num->num->num) (p :num))
                                  ((x' :num->num) (p :num))))))
                              (m :num))))))
                         ((((=) :(num->num)->(num->num)->bool)
                           (i :num->num)) (x' :num->num))))))))))
                 ((((/\) :bool->bool->bool)
                   (((?) :((num->num)->bool)->bool)
                    (\(i :num->num).
                     ((((/\) :bool->bool->bool)
                       ((FINITE :(num->bool)->bool)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              (((~) :bool->bool)
                               ((((=) :num->num->bool)
                                 ((i :num->num) (p :num)))
                                ((NUMERAL :num->num) (_0 :num)))))
                             (p :num))))))))
                      ((((/\) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(p :num).
                          ((((==>) :bool->bool->bool)
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((i :num->num) (p :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           ((prime :num->bool) (p :num))))))
                       ((((=) :num->num->bool)
                         (((nproduct :(num->bool)->(num->num)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((i :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                (p :num)))))))
                          (\(p :num).
                           ((((EXP) :num->num->num) (p :num))
                            ((i :num->num) (p :num))))))
                        ((((*) :num->num->num) (p :num)) (m :num))))))))
                  (((!) :((num->num)->bool)->bool)
                   (\(i :num->num).
                    (((!) :((num->num)->bool)->bool)
                     (\(x' :num->num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((FINITE :(num->bool)->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((i :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p :num))))))))
                           ((((/\) :bool->bool->bool)
                             (((!) :(num->bool)->bool)
                              (\(p :num).
                               ((((==>) :bool->bool->bool)
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((i :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                ((prime :num->bool) (p :num))))))
                            ((((=) :num->num->bool)
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((i :num->num) (p :num)))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     (p :num)))))))
                               (\(p :num).
                                ((((EXP) :num->num->num) (p :num))
                                 ((i :num->num) (p :num))))))
                             ((((*) :num->num->num) (p :num)) (m :num))))))
                         ((((/\) :bool->bool->bool)
                           ((FINITE :(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((x' :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num))))))))
                          ((((/\) :bool->bool->bool)
                            (((!) :(num->bool)->bool)
                             (\(p :num).
                              ((((==>) :bool->bool->bool)
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((x' :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               ((prime :num->bool) (p :num))))))
                           ((((=) :num->num->bool)
                             (((nproduct :(num->bool)->(num->num)->num)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((~) :bool->bool)
                                      ((((=) :num->num->bool)
                                        ((x' :num->num) (p :num)))
                                       ((NUMERAL :num->num) (_0 :num)))))
                                    (p :num)))))))
                              (\(p :num).
                               ((((EXP) :num->num->num) (p :num))
                                ((x' :num->num) (p :num))))))
                            ((((*) :num->num->num) (p :num)) (m :num)))))))
                       ((((=) :(num->num)->(num->num)->bool)
                         (i :num->num)) (x' :num->num))))))))))) [39]
              proof
                assume ~((m:num) = 0) [40];
                assume ~((p:num) = 0) [41];
                (((!) :((num->num)->bool)->bool)
                 (\(i :num->num).
                  ((((==>) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      (((nproduct :(num->bool)->(num->num)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              (((~) :bool->bool)
                               ((((=) :num->num->bool)
                                 ((i :num->num) (p :num)))
                                ((NUMERAL :num->num) (_0 :num)))))
                             (p :num)))))))
                       (\(p :num).
                        ((((EXP) :num->num->num) (p :num))
                         ((i :num->num) (p :num)))))) (m :num)))
                   ((((==>) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(p :num).
                       ((((==>) :bool->bool->bool)
                         (((~) :bool->bool)
                          ((((=) :num->num->bool)
                            ((i :num->num) (p :num)))
                           ((NUMERAL :num->num) (_0 :num)))))
                        ((prime :num->bool) (p :num))))))
                    ((((==>) :bool->bool->bool)
                      ((FINITE :(num->bool)->bool)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(p :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             (((~) :bool->bool)
                              ((((=) :num->num->bool)
                                ((i :num->num) (p :num)))
                               ((NUMERAL :num->num) (_0 :num)))))
                            (p :num))))))))
                     (((?) :((num->num)->bool)->bool)
                      (\(i :num->num).
                       ((((/\) :bool->bool->bool)
                         ((FINITE :(num->bool)->bool)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(p :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((i :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               (p :num))))))))
                        ((((/\) :bool->bool->bool)
                          (((!) :(num->bool)->bool)
                           (\(p :num).
                            ((((==>) :bool->bool->bool)
                              (((~) :bool->bool)
                               ((((=) :num->num->bool)
                                 ((i :num->num) (p :num)))
                                ((NUMERAL :num->num) (_0 :num)))))
                             ((prime :num->bool) (p :num))))))
                         ((((=) :num->num->bool)
                           (((nproduct :(num->bool)->(num->num)->num)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((i :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p :num)))))))
                            (\(p :num).
                             ((((EXP) :num->num->num) (p :num))
                              ((i :num->num) (p :num))))))
                          ((((*) :num->num->num) (p :num)) (m :num)))))))))))) [42]
                proof
                  let i be num->num;
                  assume (nproduct:(num->bool)->(num->num)->num)
                         {(p:num) | ~((i:num->num) (p:num) = 0)}
                         (\(p:num). (p:num) EXP (i:num->num) (p:num)) =
                         (m:num) [43];
                  assume !(p:num).
                             ~((i:num->num) (p:num) = 0)
                             ==> (prime:num->bool) (p:num) [44];
                  assume (FINITE:(num->bool)->bool)
                         {(p:num) | ~((i:num->num) (p:num) = 0)} [45];
                  !(x:num).
                      ~((if (x:num) = (p:num)
                         then (i:num->num) (p:num) + 1
                         else (i:num->num) (x:num)) =
                        0)
                      ==> (x:num) = (p:num) \/
                          ~((i:num->num) (x:num) = 0) [46]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC []),37,41,40,45,44,43;
                  ((((/\) :bool->bool->bool)
                    ((FINITE :(num->bool)->bool)
                     ((((INSERT) :num->(num->bool)->num->bool)
                       (p :num))
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(p :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((i :num->num) (p :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           (p :num)))))))))
                   ((((SUBSET) :(num->bool)->(num->bool)->bool)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(p' :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((((COND :bool->num->num->num)
                                 ((((=) :num->num->bool) (p' :num))
                                  (p :num)))
                                ((((+) :num->num->num)
                                  ((i :num->num) (p' :num)))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               ((i :num->num) (p' :num))))
                             ((NUMERAL :num->num) (_0 :num)))))
                          (p' :num)))))))
                    ((((INSERT) :num->(num->bool)->num->bool) (p :num))
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(p :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((i :num->num) (p :num)))
                             ((NUMERAL :num->num) (_0 :num)))))
                          (p :num))))))))) [47]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SUBSET; FINITE_INSERT; IN_INSERT; IN_ELIM_THM]),37,41,40,45,44,43,46;
                  ?(t:num->bool).
                      (FINITE:(num->bool)->bool) (t:num->bool) /\
                      {(p':num) | ~((if (p':num) = (p:num)
                                     then (i:num->num) (p':num) + 1
                                     else (i:num->num) (p':num)) =
                                    0)} SUBSET
                      (t:num->bool) [48]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p INSERT {p:num | ~(i p = 0)}")),37,41,40,45,44,43,47;
                  (FINITE:(num->bool)->bool)
                  {(p':num) | ~((if (p':num) = (p:num)
                                 then (i:num->num) (p':num) + 1
                                 else (i:num->num) (p':num)) =
                                0)} [49]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),37,41,40,45,44,43,48;
                  ((((==>) :bool->bool->bool)
                    ((FINITE :(num->bool)->bool)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(p' :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((((COND :bool->num->num->num)
                                 ((((=) :num->num->bool) (p' :num))
                                  (p :num)))
                                ((((+) :num->num->num)
                                  ((i :num->num) (p' :num)))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               ((i :num->num) (p' :num))))
                             ((NUMERAL :num->num) (_0 :num)))))
                          (p' :num))))))))
                   ((((/\) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(p' :num).
                       ((((==>) :bool->bool->bool)
                         (((~) :bool->bool)
                          ((((=) :num->num->bool)
                            ((((COND :bool->num->num->num)
                               ((((=) :num->num->bool) (p' :num))
                                (p :num)))
                              ((((+) :num->num->num)
                                ((i :num->num) (p' :num)))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             ((i :num->num) (p' :num))))
                           ((NUMERAL :num->num) (_0 :num)))))
                        ((prime :num->bool) (p' :num))))))
                    ((((=) :num->num->bool)
                      (((nproduct :(num->bool)->(num->num)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p' :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              (((~) :bool->bool)
                               ((((=) :num->num->bool)
                                 ((((COND :bool->num->num->num)
                                    ((((=) :num->num->bool) (p' :num))
                                     (p :num)))
                                   ((((+) :num->num->num)
                                     ((i :num->num) (p' :num)))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))
                                  ((i :num->num) (p' :num))))
                                ((NUMERAL :num->num) (_0 :num)))))
                             (p' :num)))))))
                       (\(p' :num).
                        ((((EXP) :num->num->num) (p' :num))
                         ((((COND :bool->num->num->num)
                            ((((=) :num->num->bool) (p' :num))
                             (p :num)))
                           ((((+) :num->num->num)
                             ((i :num->num) (p' :num)))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))))
                          ((i :num->num) (p' :num)))))))
                     ((((*) :num->num->num) (p :num)) (m :num))))) [50]
                  proof
                    assume (FINITE:(num->bool)->bool)
                           {(p':num) | ~((if (p':num) = (p:num)
                                          then (i:num->num) (p':num) +
                                               1
                                          else (i:num->num) (p':num)) =
                                         0)} [51];
                    !(p':num).
                        ~((if (p':num) = (p:num)
                           then (i:num->num) (p':num) + 1
                           else (i:num->num) (p':num)) =
                          0)
                        ==> (prime:num->bool) (p':num) [52]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ADD_EQ_0; ARITH_EQ]),37,41,40,45,44,43,51;
                    ((((==>) :bool->bool->bool)
                      ((FINITE :(num->bool)->bool)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(p' :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             (((~) :bool->bool)
                              ((((=) :num->num->bool)
                                ((((COND :bool->num->num->num)
                                   ((((=) :num->num->bool) (p' :num))
                                    (p :num)))
                                  ((((+) :num->num->num)
                                    ((i :num->num) (p' :num)))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 ((i :num->num) (p' :num))))
                               ((NUMERAL :num->num) (_0 :num)))))
                            (p' :num))))))))
                     ((((==>) :bool->bool->bool)
                       (((!) :(num->bool)->bool)
                        (\(p :num).
                         ((((==>) :bool->bool->bool)
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((i :num->num) (p :num)))
                             ((NUMERAL :num->num) (_0 :num)))))
                          ((prime :num->bool) (p :num))))))
                      ((((==>) :bool->bool->bool)
                        ((FINITE :(num->bool)->bool)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(p :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((i :num->num) (p :num)))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              (p :num))))))))
                       ((((==>) :bool->bool->bool)
                         (((~) :bool->bool)
                          ((((=) :num->num->bool)
                            (((nproduct :(num->bool)->(num->num)->num)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    (((~) :bool->bool)
                                     ((((=) :num->num->bool)
                                       ((i :num->num) (p :num)))
                                      ((NUMERAL :num->num) (_0 :num)))))
                                   (p :num)))))))
                             (\(p :num).
                              ((((EXP) :num->num->num) (p :num))
                               ((i :num->num) (p :num))))))
                           ((NUMERAL :num->num) (_0 :num)))))
                        ((((=) :num->num->bool)
                          (((nproduct :(num->bool)->(num->num)->num)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p' :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((((COND :bool->num->num->num)
                                        ((((=) :num->num->bool)
                                          (p' :num)) (p :num)))
                                       ((((+) :num->num->num)
                                         ((i :num->num) (p' :num)))
                                        ((NUMERAL :num->num)
                                         ((BIT1 :num->num) (_0 :num)))))
                                      ((i :num->num) (p' :num))))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p' :num)))))))
                           (\(p' :num).
                            ((((EXP) :num->num->num) (p' :num))
                             ((((COND :bool->num->num->num)
                                ((((=) :num->num->bool) (p' :num))
                                 (p :num)))
                               ((((+) :num->num->num)
                                 ((i :num->num) (p' :num)))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              ((i :num->num) (p' :num)))))))
                         ((((*) :num->num->num) (p :num))
                          (((nproduct :(num->bool)->(num->num)->num)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((i :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num)))))))
                           (\(p :num).
                            ((((EXP) :num->num->num) (p :num))
                             ((i :num->num) (p :num))))))))))) [53]
                    proof
                      assume (FINITE:(num->bool)->bool)
                             {(p':num) | ~((if (p':num) = (p:num)
                                            then (i:num->num) (p':num) +
                                                 1
                                            else (i:num->num) (p':num)) =
                                           0)} [54];
                      assume !(p:num).
                                 ~((i:num->num) (p:num) = 0)
                                 ==> (prime:num->bool) (p:num) [55];
                      assume (FINITE:(num->bool)->bool)
                             {(p:num) | ~((i:num->num) (p:num) = 0)} [56];
                      assume ~((nproduct:(num->bool)->(num->num)->num)
                               {(p:num) | ~((i:num->num) (p:num) = 0)}
                               (\(p:num).
                                    (p:num) EXP (i:num->num) (p:num)) =
                               0) [57];
                      (i:num->num) (p:num) = 0
                      ==> (p:num) EXP ((i:num->num) (p:num) + 1) =
                          (p:num) *
                          (if ~((i:num->num) (p:num) = 0)
                           then (p:num) EXP (i:num->num) (p:num)
                           else 1) [58]
                      proof
                        assume (i:num->num) (p:num) = 0 [59];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [EXP_ADD; EXP_1; EXP; MULT_AC]),37,41,57,56,55,54,59;
                      ~((i:num->num) (p:num) = 0)
                      ==> (p:num) EXP ((i:num->num) (p:num) + 1) =
                          (p:num) *
                          (if ~((i:num->num) (p:num) = 0)
                           then (p:num) EXP (i:num->num) (p:num)
                           else 1) [60]
                      proof
                        assume ~((i:num->num) (p:num) = 0) [61];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [EXP_ADD; EXP_1; EXP; MULT_AC]),37,41,57,56,55,54,61;
                      (p:num) EXP ((i:num->num) (p:num) + 1) =
                      (p:num) *
                      (if ~((i:num->num) (p:num) = 0)
                       then (p:num) EXP (i:num->num) (p:num)
                       else 1) [62]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(i:num->num) p = 0")),37,41,57,56,55,54,58,60;
                      ((((==>) :bool->bool->bool)
                        ((FINITE :(num->bool)->bool)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(p' :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((((COND :bool->num->num->num)
                                     ((((=) :num->num->bool) (p' :num))
                                      (p :num)))
                                    ((((+) :num->num->num)
                                      ((i :num->num) (p :num)))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num)))))
                                   ((i :num->num) (p' :num))))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              (p' :num))))))))
                       ((((/\) :bool->bool->bool)
                         ((FINITE :(num->bool)->bool)
                          ((((DELETE) :(num->bool)->num->num->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p' :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((((COND :bool->num->num->num)
                                        ((((=) :num->num->bool)
                                          (p' :num)) (p :num)))
                                       ((((+) :num->num->num)
                                         ((i :num->num) (p' :num)))
                                        ((NUMERAL :num->num)
                                         ((BIT1 :num->num) (_0 :num)))))
                                      ((i :num->num) (p' :num))))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p' :num))))))) (p :num))))
                        ((((/\) :bool->bool->bool)
                          ((((=) :(num->bool)->(num->bool)->bool)
                            ((((DELETE) :(num->bool)->num->num->bool)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p' :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    (((~) :bool->bool)
                                     ((((=) :num->num->bool)
                                       ((((COND :bool->num->num->num)
                                          ((((=) :num->num->bool)
                                            (p' :num)) (p :num)))
                                         ((((+) :num->num->num)
                                           ((i :num->num) (p' :num)))
                                          ((NUMERAL :num->num)
                                           ((BIT1 :num->num) (_0 :num)))))
                                        ((i :num->num) (p' :num))))
                                      ((NUMERAL :num->num) (_0 :num)))))
                                   (p' :num))))))) (p :num)))
                           ((((DELETE) :(num->bool)->num->num->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((i :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p :num))))))) (p :num))))
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           ((((==>) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (x :num))
                              ((((DELETE) :(num->bool)->num->num->bool)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p' :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((((COND :bool->num->num->num)
                                            ((((=) :num->num->bool)
                                              (p' :num)) (p :num)))
                                           ((((+) :num->num->num)
                                             ((i :num->num) (p' :num)))
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num)))))
                                          ((i :num->num) (p' :num))))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     (p' :num))))))) (p :num))))
                            ((((=) :num->num->bool)
                              ((\(p' :num).
                                ((((EXP) :num->num->num) (p' :num))
                                 ((((COND :bool->num->num->num)
                                    ((((=) :num->num->bool) (p' :num))
                                     (p :num)))
                                   ((((+) :num->num->num)
                                     ((i :num->num) (p' :num)))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))
                                  ((i :num->num) (p' :num)))))
                               (x :num)))
                             ((\(p :num).
                               ((((EXP) :num->num->num) (p :num))
                                ((i :num->num) (p :num)))) (x :num))))))))) [63]
                      proof
                        assume (FINITE:(num->bool)->bool)
                               {(p':num) | ~((if (p':num) = (p:num)
                                              then (i:num->num) (p:num) +
                                                   1
                                              else (i:num->num)
                                                   (p':num)) =
                                             0)} [64];
                        !(x:num).
                            (~(if (x:num) = (p:num)
                               then (F:bool)
                               else (i:num->num) (x:num) = 0) /\
                             ~((x:num) = (p:num))) =
                            (~((i:num->num) (x:num) = 0) /\
                             ~((x:num) = (p:num))) [65]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC []),37,41,57,56,55,64;
                        !(x:num).
                            (~(if (x:num) = (p:num)
                               then (i:num->num) (p:num) + 1 = 0
                               else (i:num->num) (x:num) = 0) /\
                             ~((x:num) = (p:num))) =
                            (~((i:num->num) (x:num) = 0) /\
                             ~((x:num) = (p:num))) [66]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_EQ_0; ARITH]),37,41,57,56,55,64,65;
                        !(x:num).
                            (~(if (x:num) = (p:num)
                               then ((=):num->num->bool)
                                    ((i:num->num) (p:num) + 1)
                               else ((=):num->num->bool)
                                    ((i:num->num) (x:num)))
                              0 /\
                             ~((x:num) = (p:num))) =
                            (~((i:num->num) (x:num) = 0) /\
                             ~((x:num) = (p:num))) [67]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COND_RATOR]),37,41,57,56,55,64,66;
                        !(x:num).
                            (~((if (x:num) = (p:num)
                                then (i:num->num) (p:num) + 1
                                else (i:num->num) (x:num)) =
                               0) /\
                             ~((x:num) = (p:num))) =
                            (~((i:num->num) (x:num) = 0) /\
                             ~((x:num) = (p:num))) [68]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COND_RAND]),37,41,57,56,55,64,67;
                      qed
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_DELETE; IN_DELETE; EXTENSION; IN_ELIM_THM])),37,41,57,56,55,64,68;
                      ((((/\) :bool->bool->bool)
                        ((FINITE :(num->bool)->bool)
                         ((((DELETE) :(num->bool)->num->num->bool)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p' :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((((COND :bool->num->num->num)
                                       ((((=) :num->num->bool)
                                         (p' :num)) (p :num)))
                                      ((((+) :num->num->num)
                                        ((i :num->num) (p' :num)))
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num)))))
                                     ((i :num->num) (p' :num))))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                (p' :num))))))) (p :num))))
                       ((((/\) :bool->bool->bool)
                         ((((=) :(num->bool)->(num->bool)->bool)
                           ((((DELETE) :(num->bool)->num->num->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p' :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((((COND :bool->num->num->num)
                                         ((((=) :num->num->bool)
                                           (p' :num)) (p :num)))
                                        ((((+) :num->num->num)
                                          ((i :num->num) (p' :num)))
                                         ((NUMERAL :num->num)
                                          ((BIT1 :num->num) (_0 :num)))))
                                       ((i :num->num) (p' :num))))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p' :num))))))) (p :num)))
                          ((((DELETE) :(num->bool)->num->num->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((i :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num))))))) (p :num))))
                        (((!) :(num->bool)->bool)
                         (\(x :num).
                          ((((==>) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (x :num))
                             ((((DELETE) :(num->bool)->num->num->bool)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p' :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((~) :bool->bool)
                                      ((((=) :num->num->bool)
                                        ((((COND :bool->num->num->num)
                                           ((((=) :num->num->bool)
                                             (p' :num)) (p :num)))
                                          ((((+) :num->num->num)
                                            ((i :num->num) (p' :num)))
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))))
                                         ((i :num->num) (p' :num))))
                                       ((NUMERAL :num->num) (_0 :num)))))
                                    (p' :num))))))) (p :num))))
                           ((((=) :num->num->bool)
                             ((\(p' :num).
                               ((((EXP) :num->num->num) (p' :num))
                                ((((COND :bool->num->num->num)
                                   ((((=) :num->num->bool) (p' :num))
                                    (p :num)))
                                  ((((+) :num->num->num)
                                    ((i :num->num) (p' :num)))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 ((i :num->num) (p' :num))))) (x :num)))
                            ((\(p :num).
                              ((((EXP) :num->num->num) (p :num))
                               ((i :num->num) (p :num)))) (x :num)))))))) [69]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (SIMP_RULE []))),37,41,57,56,55,54,63;
                      (nproduct:(num->bool)->(num->num)->num)
                      ({(p':num) | ~((if (p':num) = (p:num)
                                      then (i:num->num) (p':num) + 1
                                      else (i:num->num) (p':num)) =
                                     0)} DELETE
                       (p:num))
                      (\(p':num).
                           (p':num) EXP
                           (if (p':num) = (p:num)
                            then (i:num->num) (p':num) + 1
                            else (i:num->num) (p':num))) =
                      (nproduct:(num->bool)->(num->num)->num)
                      ({(p:num) | ~((i:num->num) (p:num) = 0)} DELETE
                       (p:num))
                      (\(p:num). (p:num) EXP (i:num->num) (p:num)) [70]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NPRODUCT_EQ_GEN),37,41,57,56,55,54,69;
                      (p:num) EXP ((i:num->num) (p:num) + 1) *
                      (nproduct:(num->bool)->(num->num)->num)
                      ({(p':num) | ~((if (p':num) = (p:num)
                                      then (i:num->num) (p':num) + 1
                                      else (i:num->num) (p':num)) =
                                     0)} DELETE
                       (p:num))
                      (\(p':num).
                           (p':num) EXP
                           (if (p':num) = (p:num)
                            then (i:num->num) (p':num) + 1
                            else (i:num->num) (p':num))) =
                      ((p:num) *
                       (if ~((i:num->num) (p:num) = 0)
                        then (p:num) EXP (i:num->num) (p:num)
                        else 1)) *
                      (nproduct:(num->bool)->(num->num)->num)
                      ({(p:num) | ~((i:num->num) (p:num) = 0)} DELETE
                       (p:num))
                      (\(p:num). (p:num) EXP (i:num->num) (p:num)) [71]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (BINOP_TAC),37,41,57,56,55,54,62,70;
                      (p:num) EXP ((i:num->num) (p:num) + 1) *
                      (nproduct:(num->bool)->(num->num)->num)
                      ({(p':num) | ~((if (p':num) = (p:num)
                                      then (i:num->num) (p':num) + 1
                                      else (i:num->num) (p':num)) =
                                     0)} DELETE
                       (p:num))
                      (\(p':num).
                           (p':num) EXP
                           (if (p':num) = (p:num)
                            then (i:num->num) (p':num) + 1
                            else (i:num->num) (p':num))) =
                      (p:num) *
                      (if ~((i:num->num) (p:num) = 0)
                       then (p:num) EXP (i:num->num) (p:num)
                       else 1) *
                      (nproduct:(num->bool)->(num->num)->num)
                      ({(p:num) | ~((i:num->num) (p:num) = 0)} DELETE
                       (p:num))
                      (\(p:num). (p:num) EXP (i:num->num) (p:num)) [72]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_ASSOC]),37,41,57,56,55,54,71;
                      ((((=) :num->num->bool)
                        ((((COND :bool->num->num->num)
                           ((FINITE :(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p' :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((((COND :bool->num->num->num)
                                        ((((=) :num->num->bool)
                                          (p' :num)) (p :num)))
                                       ((((+) :num->num->num)
                                         ((i :num->num) (p' :num)))
                                        ((NUMERAL :num->num)
                                         ((BIT1 :num->num) (_0 :num)))))
                                      ((i :num->num) (p' :num))))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p' :num))))))))
                          ((((*) :num->num->num)
                            ((((COND :bool->num->num->num)
                               ((((IN) :num->(num->bool)->bool)
                                 (p :num))
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p' :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((((COND :bool->num->num->num)
                                            ((((=) :num->num->bool)
                                              (p' :num)) (p :num)))
                                           ((((+) :num->num->num)
                                             ((i :num->num) (p' :num)))
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num)))))
                                          ((i :num->num) (p' :num))))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     (p' :num))))))))
                              ((\(p' :num).
                                ((((EXP) :num->num->num) (p' :num))
                                 ((((COND :bool->num->num->num)
                                    ((((=) :num->num->bool) (p' :num))
                                     (p :num)))
                                   ((((+) :num->num->num)
                                     ((i :num->num) (p' :num)))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))
                                  ((i :num->num) (p' :num)))))
                               (p :num)))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))))
                           (((nproduct :(num->bool)->(num->num)->num)
                             ((((DELETE) :(num->bool)->num->num->bool)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p' :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((~) :bool->bool)
                                      ((((=) :num->num->bool)
                                        ((((COND :bool->num->num->num)
                                           ((((=) :num->num->bool)
                                             (p' :num)) (p :num)))
                                          ((((+) :num->num->num)
                                            ((i :num->num) (p' :num)))
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))))
                                         ((i :num->num) (p' :num))))
                                       ((NUMERAL :num->num) (_0 :num)))))
                                    (p' :num))))))) (p :num)))
                            (\(p' :num).
                             ((((EXP) :num->num->num) (p' :num))
                              ((((COND :bool->num->num->num)
                                 ((((=) :num->num->bool) (p' :num))
                                  (p :num)))
                                ((((+) :num->num->num)
                                  ((i :num->num) (p' :num)))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               ((i :num->num) (p' :num))))))))
                         (((nproduct :(num->bool)->(num->num)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p' :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((((COND :bool->num->num->num)
                                       ((((=) :num->num->bool)
                                         (p' :num)) (p :num)))
                                      ((((+) :num->num->num)
                                        ((i :num->num) (p' :num)))
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num)))))
                                     ((i :num->num) (p' :num))))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                (p' :num)))))))
                          (\(p' :num).
                           ((((EXP) :num->num->num) (p' :num))
                            ((((COND :bool->num->num->num)
                               ((((=) :num->num->bool) (p' :num))
                                (p :num)))
                              ((((+) :num->num->num)
                                ((i :num->num) (p' :num)))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             ((i :num->num) (p' :num))))))))
                       ((((*) :num->num->num) (p :num))
                        ((((COND :bool->num->num->num)
                           ((FINITE :(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((i :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num))))))))
                          ((((*) :num->num->num)
                            ((((COND :bool->num->num->num)
                               ((((IN) :num->(num->bool)->bool)
                                 (p :num))
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((i :num->num) (p :num)))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     (p :num))))))))
                              ((\(p :num).
                                ((((EXP) :num->num->num) (p :num))
                                 ((i :num->num) (p :num)))) (p :num)))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))))
                           (((nproduct :(num->bool)->(num->num)->num)
                             ((((DELETE) :(num->bool)->num->num->bool)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((~) :bool->bool)
                                      ((((=) :num->num->bool)
                                        ((i :num->num) (p :num)))
                                       ((NUMERAL :num->num) (_0 :num)))))
                                    (p :num))))))) (p :num)))
                            (\(p :num).
                             ((((EXP) :num->num->num) (p :num))
                              ((i :num->num) (p :num)))))))
                         (((nproduct :(num->bool)->(num->num)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((i :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                (p :num)))))))
                          (\(p :num).
                           ((((EXP) :num->num->num) (p :num))
                            ((i :num->num) (p :num)))))))) [73]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM; ADD_EQ_0; ARITH])),37,41,57,56,55,54,72;
                      (!(f:num->num) (s:num->bool).
                           (nproduct:(num->bool)->(num->num)->num)
                           (s:num->bool)
                           (f:num->num) =
                           (if (FINITE:(num->bool)->bool) (s:num->bool)
                            then (if (p:num) IN (s:num->bool)
                                  then (f:num->num) (p:num)
                                  else 1) *
                                 (nproduct:(num->bool)->(num->num)->num)
                                 ((s:num->bool) DELETE (p:num))
                                 (f:num->num)
                            else (nproduct:(num->bool)->(num->num)->num)
                                 (s:num->bool)
                                 (f:num->num)))
                      ==> (nproduct:(num->bool)->(num->num)->num)
                          {(p':num) | ~((if (p':num) = (p:num)
                                         then (i:num->num) (p':num) + 1
                                         else (i:num->num) (p':num)) =
                                        0)}
                          (\(p':num).
                               (p':num) EXP
                               (if (p':num) = (p:num)
                                then (i:num->num) (p':num) + 1
                                else (i:num->num) (p':num))) =
                          (p:num) *
                          (nproduct:(num->bool)->(num->num)->num)
                          {(p:num) | ~((i:num->num) (p:num) = 0)}
                          (\(p:num). (p:num) EXP (i:num->num) (p:num)) [74]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> ONCE_REWRITE_TAC [th])),37,41,57,56,55,54,73;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "p:num") NPRODUCT_SPLITOFF_HACK)),37,41,57,56,55,54,74;
                    (nproduct:(num->bool)->(num->num)->num)
                    {(p':num) | ~((if (p':num) = (p:num)
                                   then (i:num->num) (p':num) + 1
                                   else (i:num->num) (p':num)) =
                                  0)}
                    (\(p':num).
                         (p':num) EXP
                         (if (p':num) = (p:num)
                          then (i:num->num) (p':num) + 1
                          else (i:num->num) (p':num))) =
                    (p:num) * (m:num) [75]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) SUBST_ALL_TAC SYM)),37,41,40,45,44,43,51,53;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),37,41,40,45,44,43,51,52,75;
                  ((((/\) :bool->bool->bool)
                    ((FINITE :(num->bool)->bool)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(p' :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((((COND :bool->num->num->num)
                                 ((((=) :num->num->bool) (p' :num))
                                  (p :num)))
                                ((((+) :num->num->num)
                                  ((i :num->num) (p' :num)))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               ((i :num->num) (p' :num))))
                             ((NUMERAL :num->num) (_0 :num)))))
                          (p' :num))))))))
                   ((((==>) :bool->bool->bool)
                     ((FINITE :(num->bool)->bool)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(p' :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((((COND :bool->num->num->num)
                                  ((((=) :num->num->bool) (p' :num))
                                   (p :num)))
                                 ((((+) :num->num->num)
                                   ((i :num->num) (p' :num)))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                ((i :num->num) (p' :num))))
                              ((NUMERAL :num->num) (_0 :num)))))
                           (p' :num))))))))
                    ((((/\) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(p' :num).
                        ((((==>) :bool->bool->bool)
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((((COND :bool->num->num->num)
                                ((((=) :num->num->bool) (p' :num))
                                 (p :num)))
                               ((((+) :num->num->num)
                                 ((i :num->num) (p' :num)))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              ((i :num->num) (p' :num))))
                            ((NUMERAL :num->num) (_0 :num)))))
                         ((prime :num->bool) (p' :num))))))
                     ((((=) :num->num->bool)
                       (((nproduct :(num->bool)->(num->num)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(p' :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((((COND :bool->num->num->num)
                                     ((((=) :num->num->bool) (p' :num))
                                      (p :num)))
                                    ((((+) :num->num->num)
                                      ((i :num->num) (p' :num)))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num)))))
                                   ((i :num->num) (p' :num))))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              (p' :num)))))))
                        (\(p' :num).
                         ((((EXP) :num->num->num) (p' :num))
                          ((((COND :bool->num->num->num)
                             ((((=) :num->num->bool) (p' :num))
                              (p :num)))
                            ((((+) :num->num->num)
                              ((i :num->num) (p' :num)))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))))
                           ((i :num->num) (p' :num)))))))
                      ((((*) :num->num->num) (p :num)) (m :num)))))) [76]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),37,41,40,45,44,43,49,50;
                  ((((/\) :bool->bool->bool)
                    ((FINITE :(num->bool)->bool)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(p' :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((((COND :bool->num->num->num)
                                 ((((=) :num->num->bool) (p' :num))
                                  (p :num)))
                                ((((+) :num->num->num)
                                  ((i :num->num) (p' :num)))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               ((i :num->num) (p' :num))))
                             ((NUMERAL :num->num) (_0 :num)))))
                          (p' :num))))))))
                   ((((/\) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(p' :num).
                       ((((==>) :bool->bool->bool)
                         (((~) :bool->bool)
                          ((((=) :num->num->bool)
                            ((((COND :bool->num->num->num)
                               ((((=) :num->num->bool) (p' :num))
                                (p :num)))
                              ((((+) :num->num->num)
                                ((i :num->num) (p' :num)))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             ((i :num->num) (p' :num))))
                           ((NUMERAL :num->num) (_0 :num)))))
                        ((prime :num->bool) (p' :num))))))
                    ((((=) :num->num->bool)
                      (((nproduct :(num->bool)->(num->num)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p' :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              (((~) :bool->bool)
                               ((((=) :num->num->bool)
                                 ((((COND :bool->num->num->num)
                                    ((((=) :num->num->bool) (p' :num))
                                     (p :num)))
                                   ((((+) :num->num->num)
                                     ((i :num->num) (p' :num)))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))
                                  ((i :num->num) (p' :num))))
                                ((NUMERAL :num->num) (_0 :num)))))
                             (p' :num)))))))
                       (\(p' :num).
                        ((((EXP) :num->num->num) (p' :num))
                         ((((COND :bool->num->num->num)
                            ((((=) :num->num->bool) (p' :num))
                             (p :num)))
                           ((((+) :num->num->num)
                             ((i :num->num) (p' :num)))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))))
                          ((i :num->num) (p' :num)))))))
                     ((((*) :num->num->num) (p :num)) (m :num))))) [77]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a /\\ (a ==> b) ==> a /\\ b"))),37,41,40,45,44,43,76;
                  ((((/\) :bool->bool->bool)
                    ((FINITE :(num->bool)->bool)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(p' :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((\(q :num).
                                ((((COND :bool->num->num->num)
                                   ((((=) :num->num->bool) (q :num))
                                    (p :num)))
                                  ((((+) :num->num->num)
                                    ((i :num->num) (q :num)))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 ((i :num->num) (q :num)))) (p' :num)))
                             ((NUMERAL :num->num) (_0 :num)))))
                          (p' :num))))))))
                   ((((/\) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(p' :num).
                       ((((==>) :bool->bool->bool)
                         (((~) :bool->bool)
                          ((((=) :num->num->bool)
                            ((\(q :num).
                              ((((COND :bool->num->num->num)
                                 ((((=) :num->num->bool) (q :num))
                                  (p :num)))
                                ((((+) :num->num->num)
                                  ((i :num->num) (q :num)))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               ((i :num->num) (q :num)))) (p' :num)))
                           ((NUMERAL :num->num) (_0 :num)))))
                        ((prime :num->bool) (p' :num))))))
                    ((((=) :num->num->bool)
                      (((nproduct :(num->bool)->(num->num)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p' :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              (((~) :bool->bool)
                               ((((=) :num->num->bool)
                                 ((\(q :num).
                                   ((((COND :bool->num->num->num)
                                      ((((=) :num->num->bool) (q :num))
                                       (p :num)))
                                     ((((+) :num->num->num)
                                       ((i :num->num) (q :num)))
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num)))))
                                    ((i :num->num) (q :num))))
                                  (p' :num)))
                                ((NUMERAL :num->num) (_0 :num)))))
                             (p' :num)))))))
                       (\(p' :num).
                        ((((EXP) :num->num->num) (p' :num))
                         ((\(q :num).
                           ((((COND :bool->num->num->num)
                              ((((=) :num->num->bool) (q :num))
                               (p :num)))
                             ((((+) :num->num->num)
                               ((i :num->num) (q :num)))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))))
                            ((i :num->num) (q :num)))) (p' :num))))))
                     ((((*) :num->num->num) (p :num)) (m :num))))) [78]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),37,41,40,45,44,43,77;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\q:num. if q = p then i(q) + 1 else i(q)")),37,41,40,45,44,43,78;
                ((((==>) :bool->bool->bool)
                  (((?) :((num->num)->bool)->bool)
                   (\(i :num->num).
                    ((((/\) :bool->bool->bool)
                      ((FINITE :(num->bool)->bool)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(p :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             (((~) :bool->bool)
                              ((((=) :num->num->bool)
                                ((i :num->num) (p :num)))
                               ((NUMERAL :num->num) (_0 :num)))))
                            (p :num))))))))
                     ((((/\) :bool->bool->bool)
                       (((!) :(num->bool)->bool)
                        (\(p :num).
                         ((((==>) :bool->bool->bool)
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((i :num->num) (p :num)))
                             ((NUMERAL :num->num) (_0 :num)))))
                          ((prime :num->bool) (p :num))))))
                      ((((=) :num->num->bool)
                        (((nproduct :(num->bool)->(num->num)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(p :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((i :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               (p :num)))))))
                         (\(p :num).
                          ((((EXP) :num->num->num) (p :num))
                           ((i :num->num) (p :num)))))) (m :num)))))))
                 (((?) :((num->num)->bool)->bool)
                  (\(i :num->num).
                   ((((/\) :bool->bool->bool)
                     ((FINITE :(num->bool)->bool)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(p :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((i :num->num) (p :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           (p :num))))))))
                    ((((/\) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(p :num).
                        ((((==>) :bool->bool->bool)
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((i :num->num) (p :num)))
                            ((NUMERAL :num->num) (_0 :num)))))
                         ((prime :num->bool) (p :num))))))
                     ((((=) :num->num->bool)
                       (((nproduct :(num->bool)->(num->num)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(p :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((i :num->num) (p :num)))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              (p :num)))))))
                        (\(p :num).
                         ((((EXP) :num->num->num) (p :num))
                          ((i :num->num) (p :num))))))
                      ((((*) :num->num->num) (p :num)) (m :num)))))))) [79]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "i:num->num") STRIP_ASSUME_TAC)),37,41,40,42;
                ((((==>) :bool->bool->bool)
                  (((!) :((num->num)->bool)->bool)
                   (\(i :num->num).
                    (((!) :((num->num)->bool)->bool)
                     (\(x' :num->num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((FINITE :(num->bool)->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((i :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p :num))))))))
                           ((((/\) :bool->bool->bool)
                             (((!) :(num->bool)->bool)
                              (\(p :num).
                               ((((==>) :bool->bool->bool)
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((i :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                ((prime :num->bool) (p :num))))))
                            ((((=) :num->num->bool)
                              ((((*) :num->num->num)
                                ((((EXP) :num->num->num) (p :num))
                                 ((i :num->num) (p :num))))
                               (((nproduct :(num->bool)->(num->num)->num)
                                 ((((DELETE) :(num->bool)->num->num->bool)
                                   ((GSPEC :(num->bool)->num->bool)
                                    (\(v :num).
                                     (((?) :(num->bool)->bool)
                                      (\(p :num).
                                       ((((SETSPEC :num->bool->num->bool)
                                          (v :num))
                                         (((~) :bool->bool)
                                          ((((=) :num->num->bool)
                                            ((i :num->num) (p :num)))
                                           ((NUMERAL :num->num)
                                            (_0 :num))))) (p :num)))))))
                                  (p :num)))
                                (\(p :num).
                                 ((((EXP) :num->num->num) (p :num))
                                  ((i :num->num) (p :num)))))))
                             (m :num)))))
                         ((((/\) :bool->bool->bool)
                           ((FINITE :(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((x' :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num))))))))
                          ((((/\) :bool->bool->bool)
                            (((!) :(num->bool)->bool)
                             (\(p :num).
                              ((((==>) :bool->bool->bool)
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((x' :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               ((prime :num->bool) (p :num))))))
                           ((((=) :num->num->bool)
                             ((((*) :num->num->num)
                               ((((EXP) :num->num->num) (p :num))
                                ((x' :num->num) (p :num))))
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((((DELETE) :(num->bool)->num->num->bool)
                                  ((GSPEC :(num->bool)->num->bool)
                                   (\(v :num).
                                    (((?) :(num->bool)->bool)
                                     (\(p :num).
                                      ((((SETSPEC :num->bool->num->bool)
                                         (v :num))
                                        (((~) :bool->bool)
                                         ((((=) :num->num->bool)
                                           ((x' :num->num) (p :num)))
                                          ((NUMERAL :num->num)
                                           (_0 :num))))) (p :num)))))))
                                 (p :num)))
                               (\(p :num).
                                ((((EXP) :num->num->num) (p :num))
                                 ((x' :num->num) (p :num)))))))
                            (m :num))))))
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((=) :num->num->bool)
                           ((i :num->num) (x :num)))
                          ((x' :num->num) (x :num)))))))))))
                 (((!) :((num->num)->bool)->bool)
                  (\(i :num->num).
                   (((!) :((num->num)->bool)->bool)
                    (\(x' :num->num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((FINITE :(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((i :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num))))))))
                          ((((/\) :bool->bool->bool)
                            (((!) :(num->bool)->bool)
                             (\(p :num).
                              ((((==>) :bool->bool->bool)
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((i :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               ((prime :num->bool) (p :num))))))
                           ((((=) :num->num->bool)
                             ((((*) :num->num->num)
                               ((((EXP) :num->num->num) (p :num))
                                ((i :num->num) (p :num))))
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((((DELETE) :(num->bool)->num->num->bool)
                                  ((GSPEC :(num->bool)->num->bool)
                                   (\(v :num).
                                    (((?) :(num->bool)->bool)
                                     (\(p :num).
                                      ((((SETSPEC :num->bool->num->bool)
                                         (v :num))
                                        (((~) :bool->bool)
                                         ((((=) :num->num->bool)
                                           ((i :num->num) (p :num)))
                                          ((NUMERAL :num->num)
                                           (_0 :num))))) (p :num)))))))
                                 (p :num)))
                               (\(p :num).
                                ((((EXP) :num->num->num) (p :num))
                                 ((i :num->num) (p :num)))))))
                            ((((*) :num->num->num) (p :num)) (m :num))))))
                        ((((/\) :bool->bool->bool)
                          ((FINITE :(num->bool)->bool)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((x' :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                (p :num))))))))
                         ((((/\) :bool->bool->bool)
                           (((!) :(num->bool)->bool)
                            (\(p :num).
                             ((((==>) :bool->bool->bool)
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((x' :num->num) (p :num)))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              ((prime :num->bool) (p :num))))))
                          ((((=) :num->num->bool)
                            ((((*) :num->num->num)
                              ((((EXP) :num->num->num) (p :num))
                               ((x' :num->num) (p :num))))
                             (((nproduct :(num->bool)->(num->num)->num)
                               ((((DELETE) :(num->bool)->num->num->bool)
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       (((~) :bool->bool)
                                        ((((=) :num->num->bool)
                                          ((x' :num->num) (p :num)))
                                         ((NUMERAL :num->num)
                                          (_0 :num))))) (p :num)))))))
                                (p :num)))
                              (\(p :num).
                               ((((EXP) :num->num->num) (p :num))
                                ((x' :num->num) (p :num)))))))
                           ((((*) :num->num->num) (p :num)) (m :num)))))))
                      (((!) :(num->bool)->bool)
                       (\(x :num).
                        ((((=) :num->num->bool)
                          ((i :num->num) (x :num)))
                         ((x' :num->num) (x :num))))))))))) [80]
                proof
                  assume (((!) :((num->num)->bool)->bool)
                          (\(i :num->num).
                           (((!) :((num->num)->bool)->bool)
                            (\(x' :num->num).
                             ((((==>) :bool->bool->bool)
                               ((((/\) :bool->bool->bool)
                                 ((((/\) :bool->bool->bool)
                                   ((FINITE :(num->bool)->bool)
                                    ((GSPEC :(num->bool)->num->bool)
                                     (\(v :num).
                                      (((?) :(num->bool)->bool)
                                       (\(p :num).
                                        ((((SETSPEC :num->bool->num->bool)
                                           (v :num))
                                          (((~) :bool->bool)
                                           ((((=) :num->num->bool)
                                             ((i :num->num) (p :num)))
                                            ((NUMERAL :num->num)
                                             (_0 :num))))) (p :num))))))))
                                  ((((/\) :bool->bool->bool)
                                    (((!) :(num->bool)->bool)
                                     (\(p :num).
                                      ((((==>) :bool->bool->bool)
                                        (((~) :bool->bool)
                                         ((((=) :num->num->bool)
                                           ((i :num->num) (p :num)))
                                          ((NUMERAL :num->num)
                                           (_0 :num)))))
                                       ((prime :num->bool) (p :num))))))
                                   ((((=) :num->num->bool)
                                     ((((*) :num->num->num)
                                       ((((EXP) :num->num->num)
                                         (p :num))
                                        ((i :num->num) (p :num))))
                                      (((nproduct :(num->bool)->(num->num)->num)
                                        ((((DELETE) :(num->bool)->num->num->bool)
                                          ((GSPEC :(num->bool)->num->bool)
                                           (\(v :num).
                                            (((?) :(num->bool)->bool)
                                             (\(p :num).
                                              ((((SETSPEC :num->bool->num->bool)
                                                 (v :num))
                                                (((~) :bool->bool)
                                                 ((((=) :num->num->bool)
                                                   ((i :num->num)
                                                    (p :num)))
                                                  ((NUMERAL :num->num)
                                                   (_0 :num)))))
                                               (p :num))))))) (p :num)))
                                       (\(p :num).
                                        ((((EXP) :num->num->num)
                                          (p :num))
                                         ((i :num->num) (p :num)))))))
                                    (m :num)))))
                                ((((/\) :bool->bool->bool)
                                  ((FINITE :(num->bool)->bool)
                                   ((GSPEC :(num->bool)->num->bool)
                                    (\(v :num).
                                     (((?) :(num->bool)->bool)
                                      (\(p :num).
                                       ((((SETSPEC :num->bool->num->bool)
                                          (v :num))
                                         (((~) :bool->bool)
                                          ((((=) :num->num->bool)
                                            ((x' :num->num) (p :num)))
                                           ((NUMERAL :num->num)
                                            (_0 :num))))) (p :num))))))))
                                 ((((/\) :bool->bool->bool)
                                   (((!) :(num->bool)->bool)
                                    (\(p :num).
                                     ((((==>) :bool->bool->bool)
                                       (((~) :bool->bool)
                                        ((((=) :num->num->bool)
                                          ((x' :num->num) (p :num)))
                                         ((NUMERAL :num->num)
                                          (_0 :num)))))
                                      ((prime :num->bool) (p :num))))))
                                  ((((=) :num->num->bool)
                                    ((((*) :num->num->num)
                                      ((((EXP) :num->num->num)
                                        (p :num))
                                       ((x' :num->num) (p :num))))
                                     (((nproduct :(num->bool)->(num->num)->num)
                                       ((((DELETE) :(num->bool)->num->num->bool)
                                         ((GSPEC :(num->bool)->num->bool)
                                          (\(v :num).
                                           (((?) :(num->bool)->bool)
                                            (\(p :num).
                                             ((((SETSPEC :num->bool->num->bool)
                                                (v :num))
                                               (((~) :bool->bool)
                                                ((((=) :num->num->bool)
                                                  ((x' :num->num)
                                                   (p :num)))
                                                 ((NUMERAL :num->num)
                                                  (_0 :num)))))
                                              (p :num))))))) (p :num)))
                                      (\(p :num).
                                       ((((EXP) :num->num->num)
                                         (p :num))
                                        ((x' :num->num) (p :num)))))))
                                   (m :num))))))
                              (((!) :(num->bool)->bool)
                               (\(x :num).
                                ((((=) :num->num->bool)
                                  ((i :num->num) (x :num)))
                                 ((x' :num->num) (x :num)))))))))) [81];
                  (((!) :((num->num)->bool)->bool)
                   (\(j :num->num).
                    (((!) :((num->num)->bool)->bool)
                     (\(k :num->num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((FINITE :(num->bool)->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((j :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p :num))))))))
                           ((((/\) :bool->bool->bool)
                             (((!) :(num->bool)->bool)
                              (\(p :num).
                               ((((==>) :bool->bool->bool)
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((j :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                ((prime :num->bool) (p :num))))))
                            ((((=) :num->num->bool)
                              ((((*) :num->num->num)
                                ((((EXP) :num->num->num) (p :num))
                                 ((j :num->num) (p :num))))
                               (((nproduct :(num->bool)->(num->num)->num)
                                 ((((DELETE) :(num->bool)->num->num->bool)
                                   ((GSPEC :(num->bool)->num->bool)
                                    (\(v :num).
                                     (((?) :(num->bool)->bool)
                                      (\(p :num).
                                       ((((SETSPEC :num->bool->num->bool)
                                          (v :num))
                                         (((~) :bool->bool)
                                          ((((=) :num->num->bool)
                                            ((j :num->num) (p :num)))
                                           ((NUMERAL :num->num)
                                            (_0 :num))))) (p :num)))))))
                                  (p :num)))
                                (\(p :num).
                                 ((((EXP) :num->num->num) (p :num))
                                  ((j :num->num) (p :num)))))))
                             ((((*) :num->num->num) (p :num)) (m :num))))))
                         ((((/\) :bool->bool->bool)
                           ((FINITE :(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((k :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num))))))))
                          ((((/\) :bool->bool->bool)
                            (((!) :(num->bool)->bool)
                             (\(p :num).
                              ((((==>) :bool->bool->bool)
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((k :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               ((prime :num->bool) (p :num))))))
                           ((((=) :num->num->bool)
                             ((((*) :num->num->num)
                               ((((EXP) :num->num->num) (p :num))
                                ((k :num->num) (p :num))))
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((((DELETE) :(num->bool)->num->num->bool)
                                  ((GSPEC :(num->bool)->num->bool)
                                   (\(v :num).
                                    (((?) :(num->bool)->bool)
                                     (\(p :num).
                                      ((((SETSPEC :num->bool->num->bool)
                                         (v :num))
                                        (((~) :bool->bool)
                                         ((((=) :num->num->bool)
                                           ((k :num->num) (p :num)))
                                          ((NUMERAL :num->num)
                                           (_0 :num))))) (p :num)))))))
                                 (p :num)))
                               (\(p :num).
                                ((((EXP) :num->num->num) (p :num))
                                 ((k :num->num) (p :num)))))))
                            ((((*) :num->num->num) (p :num)) (m :num)))))))
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((=) :num->num->bool)
                           ((j :num->num) (x :num)))
                          ((k :num->num) (x :num)))))))))) [82]
                  proof
                    let j k be num->num;
                    ((((==>) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((((*) :num->num->num)
                          ((((EXP) :num->num->num) (p :num))
                           ((k :num->num) (p :num))))
                         (((nproduct :(num->bool)->(num->num)->num)
                           ((((DELETE) :(num->bool)->num->num->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((k :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p :num))))))) (p :num)))
                          (\(p :num).
                           ((((EXP) :num->num->num) (p :num))
                            ((k :num->num) (p :num)))))))
                       ((((*) :num->num->num) (p :num)) (m :num))))
                     ((((==>) :bool->bool->bool)
                       (((!) :(num->bool)->bool)
                        (\(p :num).
                         ((((==>) :bool->bool->bool)
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((k :num->num) (p :num)))
                             ((NUMERAL :num->num) (_0 :num)))))
                          ((prime :num->bool) (p :num))))))
                      ((((==>) :bool->bool->bool)
                        ((FINITE :(num->bool)->bool)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(p :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((k :num->num) (p :num)))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              (p :num))))))))
                       ((((==>) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((((*) :num->num->num)
                             ((((EXP) :num->num->num) (p :num))
                              ((j :num->num) (p :num))))
                            (((nproduct :(num->bool)->(num->num)->num)
                              ((((DELETE) :(num->bool)->num->num->bool)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((j :num->num) (p :num)))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     (p :num))))))) (p :num)))
                             (\(p :num).
                              ((((EXP) :num->num->num) (p :num))
                               ((j :num->num) (p :num)))))))
                          ((((*) :num->num->num) (p :num)) (m :num))))
                        ((((==>) :bool->bool->bool)
                          (((!) :(num->bool)->bool)
                           (\(p :num).
                            ((((==>) :bool->bool->bool)
                              (((~) :bool->bool)
                               ((((=) :num->num->bool)
                                 ((j :num->num) (p :num)))
                                ((NUMERAL :num->num) (_0 :num)))))
                             ((prime :num->bool) (p :num))))))
                         ((((==>) :bool->bool->bool)
                           ((FINITE :(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((j :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num))))))))
                          (((!) :(num->bool)->bool)
                           (\(x :num).
                            ((((=) :num->num->bool)
                              ((j :num->num) (x :num)))
                             ((k :num->num) (x :num))))))))))) [83]
                    proof
                      assume (p:num) EXP (k:num->num) (p:num) *
                             (nproduct:(num->bool)->(num->num)->num)
                             ({(p:num) | ~((k:num->num) (p:num) = 0)} DELETE
                              (p:num))
                             (\(p:num).
                                  (p:num) EXP (k:num->num) (p:num)) =
                             (p:num) * (m:num) [84];
                      assume !(p:num).
                                 ~((k:num->num) (p:num) = 0)
                                 ==> (prime:num->bool) (p:num) [85];
                      assume (FINITE:(num->bool)->bool)
                             {(p:num) | ~((k:num->num) (p:num) = 0)} [86];
                      assume (p:num) EXP (j:num->num) (p:num) *
                             (nproduct:(num->bool)->(num->num)->num)
                             ({(p:num) | ~((j:num->num) (p:num) = 0)} DELETE
                              (p:num))
                             (\(p:num).
                                  (p:num) EXP (j:num->num) (p:num)) =
                             (p:num) * (m:num) [87];
                      assume !(p:num).
                                 ~((j:num->num) (p:num) = 0)
                                 ==> (prime:num->bool) (p:num) [88];
                      assume (FINITE:(num->bool)->bool)
                             {(p:num) | ~((j:num->num) (p:num) = 0)} [89];
                      ((((==>) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((((*) :num->num->num)
                            ((((EXP) :num->num->num) (p :num))
                             ((((-) :num->num->num)
                               ((j :num->num) (p :num)))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))))
                           (((nproduct :(num->bool)->(num->num)->num)
                             ((((DELETE) :(num->bool)->num->num->bool)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((~) :bool->bool)
                                      ((((=) :num->num->bool)
                                        ((j :num->num) (p :num)))
                                       ((NUMERAL :num->num) (_0 :num)))))
                                    (p :num))))))) (p :num)))
                            (\(p :num).
                             ((((EXP) :num->num->num) (p :num))
                              ((j :num->num) (p :num))))))) (m :num)))
                       ((((==>) :bool->bool->bool)
                         (((~) :bool->bool)
                          ((((=) :num->num->bool)
                            ((j :num->num) (p :num)))
                           ((NUMERAL :num->num) (_0 :num)))))
                        ((((==>) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((k :num->num) (p :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           ((((=) :num->num->bool)
                             ((((*) :num->num->num)
                               ((((EXP) :num->num->num) (p :num))
                                ((((-) :num->num->num)
                                  ((k :num->num) (p :num)))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((((DELETE) :(num->bool)->num->num->bool)
                                  ((GSPEC :(num->bool)->num->bool)
                                   (\(v :num).
                                    (((?) :(num->bool)->bool)
                                     (\(p :num).
                                      ((((SETSPEC :num->bool->num->bool)
                                         (v :num))
                                        (((~) :bool->bool)
                                         ((((=) :num->num->bool)
                                           ((k :num->num) (p :num)))
                                          ((NUMERAL :num->num)
                                           (_0 :num))))) (p :num)))))))
                                 (p :num)))
                               (\(p :num).
                                ((((EXP) :num->num->num) (p :num))
                                 ((k :num->num) (p :num)))))))
                            (m :num))))
                         ((((==>) :bool->bool->bool)
                           ((((==>) :bool->bool->bool)
                             ((((/\) :bool->bool->bool)
                               ((((/\) :bool->bool->bool)
                                 ((FINITE :(num->bool)->bool)
                                  ((GSPEC :(num->bool)->num->bool)
                                   (\(v :num).
                                    (((?) :(num->bool)->bool)
                                     (\(p' :num).
                                      ((((SETSPEC :num->bool->num->bool)
                                         (v :num))
                                        (((~) :bool->bool)
                                         ((((=) :num->num->bool)
                                           ((((COND :bool->num->num->num)
                                              ((((=) :num->num->bool)
                                                (p' :num)) (p :num)))
                                             ((((-) :num->num->num)
                                               ((j :num->num)
                                                (p' :num)))
                                              ((NUMERAL :num->num)
                                               ((BIT1 :num->num)
                                                (_0 :num)))))
                                            ((j :num->num) (p' :num))))
                                          ((NUMERAL :num->num)
                                           (_0 :num))))) (p' :num))))))))
                                ((((/\) :bool->bool->bool)
                                  (((!) :(num->bool)->bool)
                                   (\(p' :num).
                                    ((((==>) :bool->bool->bool)
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((((COND :bool->num->num->num)
                                            ((((=) :num->num->bool)
                                              (p' :num)) (p :num)))
                                           ((((-) :num->num->num)
                                             ((j :num->num) (p' :num)))
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num)))))
                                          ((j :num->num) (p' :num))))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     ((prime :num->bool) (p' :num))))))
                                 ((((=) :num->num->bool)
                                   ((((*) :num->num->num)
                                     ((((EXP) :num->num->num) (p :num))
                                      ((((-) :num->num->num)
                                        ((j :num->num) (p :num)))
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num))))))
                                    (((nproduct :(num->bool)->(num->num)->num)
                                      ((((DELETE) :(num->bool)->num->num->bool)
                                        ((GSPEC :(num->bool)->num->bool)
                                         (\(v :num).
                                          (((?) :(num->bool)->bool)
                                           (\(p' :num).
                                            ((((SETSPEC :num->bool->num->bool)
                                               (v :num))
                                              (((~) :bool->bool)
                                               ((((=) :num->num->bool)
                                                 ((((COND :bool->num->num->num)
                                                    ((((=) :num->num->bool)
                                                      (p' :num))
                                                     (p :num)))
                                                   ((((-) :num->num->num)
                                                     ((j :num->num)
                                                      (p' :num)))
                                                    ((NUMERAL :num->num)
                                                     ((BIT1 :num->num)
                                                      (_0 :num)))))
                                                  ((j :num->num)
                                                   (p' :num))))
                                                ((NUMERAL :num->num)
                                                 (_0 :num)))))
                                             (p' :num))))))) (p :num)))
                                     (\(p' :num).
                                      ((((EXP) :num->num->num)
                                        (p' :num))
                                       ((((COND :bool->num->num->num)
                                          ((((=) :num->num->bool)
                                            (p' :num)) (p :num)))
                                         ((((-) :num->num->num)
                                           ((j :num->num) (p' :num)))
                                          ((NUMERAL :num->num)
                                           ((BIT1 :num->num) (_0 :num)))))
                                        ((j :num->num) (p' :num))))))))
                                  (m :num)))))
                              ((((/\) :bool->bool->bool)
                                ((FINITE :(num->bool)->bool)
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p' :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       (((~) :bool->bool)
                                        ((((=) :num->num->bool)
                                          ((((COND :bool->num->num->num)
                                             ((((=) :num->num->bool)
                                               (p' :num)) (p :num)))
                                            ((((-) :num->num->num)
                                              ((k :num->num) (p' :num)))
                                             ((NUMERAL :num->num)
                                              ((BIT1 :num->num)
                                               (_0 :num)))))
                                           ((k :num->num) (p' :num))))
                                         ((NUMERAL :num->num)
                                          (_0 :num))))) (p' :num))))))))
                               ((((/\) :bool->bool->bool)
                                 (((!) :(num->bool)->bool)
                                  (\(p' :num).
                                   ((((==>) :bool->bool->bool)
                                     (((~) :bool->bool)
                                      ((((=) :num->num->bool)
                                        ((((COND :bool->num->num->num)
                                           ((((=) :num->num->bool)
                                             (p' :num)) (p :num)))
                                          ((((-) :num->num->num)
                                            ((k :num->num) (p' :num)))
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))))
                                         ((k :num->num) (p' :num))))
                                       ((NUMERAL :num->num) (_0 :num)))))
                                    ((prime :num->bool) (p' :num))))))
                                ((((=) :num->num->bool)
                                  ((((*) :num->num->num)
                                    ((((EXP) :num->num->num) (p :num))
                                     ((((-) :num->num->num)
                                       ((k :num->num) (p :num)))
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))
                                   (((nproduct :(num->bool)->(num->num)->num)
                                     ((((DELETE) :(num->bool)->num->num->bool)
                                       ((GSPEC :(num->bool)->num->bool)
                                        (\(v :num).
                                         (((?) :(num->bool)->bool)
                                          (\(p' :num).
                                           ((((SETSPEC :num->bool->num->bool)
                                              (v :num))
                                             (((~) :bool->bool)
                                              ((((=) :num->num->bool)
                                                ((((COND :bool->num->num->num)
                                                   ((((=) :num->num->bool)
                                                     (p' :num))
                                                    (p :num)))
                                                  ((((-) :num->num->num)
                                                    ((k :num->num)
                                                     (p' :num)))
                                                   ((NUMERAL :num->num)
                                                    ((BIT1 :num->num)
                                                     (_0 :num)))))
                                                 ((k :num->num)
                                                  (p' :num))))
                                               ((NUMERAL :num->num)
                                                (_0 :num)))))
                                            (p' :num))))))) (p :num)))
                                    (\(p' :num).
                                     ((((EXP) :num->num->num)
                                       (p' :num))
                                      ((((COND :bool->num->num->num)
                                         ((((=) :num->num->bool)
                                           (p' :num)) (p :num)))
                                        ((((-) :num->num->num)
                                          ((k :num->num) (p' :num)))
                                         ((NUMERAL :num->num)
                                          ((BIT1 :num->num) (_0 :num)))))
                                       ((k :num->num) (p' :num))))))))
                                 (m :num))))))
                            (((!) :(num->bool)->bool)
                             (\(x :num).
                              ((((=) :num->num->bool)
                                ((((COND :bool->num->num->num)
                                   ((((=) :num->num->bool) (x :num))
                                    (p :num)))
                                  ((((-) :num->num->num)
                                    ((j :num->num) (x :num)))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 ((j :num->num) (x :num))))
                               ((((COND :bool->num->num->num)
                                  ((((=) :num->num->bool) (x :num))
                                   (p :num)))
                                 ((((-) :num->num->num)
                                   ((k :num->num) (x :num)))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                ((k :num->num) (x :num))))))))
                          (((!) :(num->bool)->bool)
                           (\(x :num).
                            ((((=) :num->num->bool)
                              ((j :num->num) (x :num)))
                             ((k :num->num) (x :num))))))))) [90]
                      proof
                        assume (p:num) EXP ((j:num->num) (p:num) - 1) *
                               (nproduct:(num->bool)->(num->num)->num)
                               ({(p:num) | ~((j:num->num) (p:num) = 0)} DELETE
                                (p:num))
                               (\(p:num).
                                    (p:num) EXP (j:num->num) (p:num)) =
                               (m:num) [91];
                        assume ~((j:num->num) (p:num) = 0) [92];
                        ((((==>) :bool->bool->bool)
                          ((((=) :num->num->bool)
                            ((((*) :num->num->num)
                              ((((EXP) :num->num->num) (p :num))
                               ((((-) :num->num->num)
                                 ((k :num->num) (p :num)))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             (((nproduct :(num->bool)->(num->num)->num)
                               ((((DELETE) :(num->bool)->num->num->bool)
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       (((~) :bool->bool)
                                        ((((=) :num->num->bool)
                                          ((k :num->num) (p :num)))
                                         ((NUMERAL :num->num)
                                          (_0 :num))))) (p :num)))))))
                                (p :num)))
                              (\(p :num).
                               ((((EXP) :num->num->num) (p :num))
                                ((k :num->num) (p :num))))))) (m :num)))
                         ((((==>) :bool->bool->bool)
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((k :num->num) (p :num)))
                             ((NUMERAL :num->num) (_0 :num)))))
                          ((((==>) :bool->bool->bool)
                            ((((==>) :bool->bool->bool)
                              ((((/\) :bool->bool->bool)
                                ((((/\) :bool->bool->bool)
                                  ((FINITE :(num->bool)->bool)
                                   ((GSPEC :(num->bool)->num->bool)
                                    (\(v :num).
                                     (((?) :(num->bool)->bool)
                                      (\(p' :num).
                                       ((((SETSPEC :num->bool->num->bool)
                                          (v :num))
                                         (((~) :bool->bool)
                                          ((((=) :num->num->bool)
                                            ((((COND :bool->num->num->num)
                                               ((((=) :num->num->bool)
                                                 (p' :num)) (p :num)))
                                              ((((-) :num->num->num)
                                                ((j :num->num)
                                                 (p' :num)))
                                               ((NUMERAL :num->num)
                                                ((BIT1 :num->num)
                                                 (_0 :num)))))
                                             ((j :num->num) (p' :num))))
                                           ((NUMERAL :num->num)
                                            (_0 :num))))) (p' :num))))))))
                                 ((((/\) :bool->bool->bool)
                                   (((!) :(num->bool)->bool)
                                    (\(p' :num).
                                     ((((==>) :bool->bool->bool)
                                       (((~) :bool->bool)
                                        ((((=) :num->num->bool)
                                          ((((COND :bool->num->num->num)
                                             ((((=) :num->num->bool)
                                               (p' :num)) (p :num)))
                                            ((((-) :num->num->num)
                                              ((j :num->num) (p' :num)))
                                             ((NUMERAL :num->num)
                                              ((BIT1 :num->num)
                                               (_0 :num)))))
                                           ((j :num->num) (p' :num))))
                                         ((NUMERAL :num->num)
                                          (_0 :num)))))
                                      ((prime :num->bool) (p' :num))))))
                                  ((((=) :num->num->bool)
                                    ((((*) :num->num->num)
                                      ((((EXP) :num->num->num)
                                        (p :num))
                                       ((((-) :num->num->num)
                                         ((j :num->num) (p :num)))
                                        ((NUMERAL :num->num)
                                         ((BIT1 :num->num) (_0 :num))))))
                                     (((nproduct :(num->bool)->(num->num)->num)
                                       ((((DELETE) :(num->bool)->num->num->bool)
                                         ((GSPEC :(num->bool)->num->bool)
                                          (\(v :num).
                                           (((?) :(num->bool)->bool)
                                            (\(p' :num).
                                             ((((SETSPEC :num->bool->num->bool)
                                                (v :num))
                                               (((~) :bool->bool)
                                                ((((=) :num->num->bool)
                                                  ((((COND :bool->num->num->num)
                                                     ((((=) :num->num->bool)
                                                       (p' :num))
                                                      (p :num)))
                                                    ((((-) :num->num->num)
                                                      ((j :num->num)
                                                       (p' :num)))
                                                     ((NUMERAL :num->num)
                                                      ((BIT1 :num->num)
                                                       (_0 :num)))))
                                                   ((j :num->num)
                                                    (p' :num))))
                                                 ((NUMERAL :num->num)
                                                  (_0 :num)))))
                                              (p' :num))))))) (p :num)))
                                      (\(p' :num).
                                       ((((EXP) :num->num->num)
                                         (p' :num))
                                        ((((COND :bool->num->num->num)
                                           ((((=) :num->num->bool)
                                             (p' :num)) (p :num)))
                                          ((((-) :num->num->num)
                                            ((j :num->num) (p' :num)))
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))))
                                         ((j :num->num) (p' :num))))))))
                                   (m :num)))))
                               ((((/\) :bool->bool->bool)
                                 ((FINITE :(num->bool)->bool)
                                  ((GSPEC :(num->bool)->num->bool)
                                   (\(v :num).
                                    (((?) :(num->bool)->bool)
                                     (\(p' :num).
                                      ((((SETSPEC :num->bool->num->bool)
                                         (v :num))
                                        (((~) :bool->bool)
                                         ((((=) :num->num->bool)
                                           ((((COND :bool->num->num->num)
                                              ((((=) :num->num->bool)
                                                (p' :num)) (p :num)))
                                             ((((-) :num->num->num)
                                               ((k :num->num)
                                                (p' :num)))
                                              ((NUMERAL :num->num)
                                               ((BIT1 :num->num)
                                                (_0 :num)))))
                                            ((k :num->num) (p' :num))))
                                          ((NUMERAL :num->num)
                                           (_0 :num))))) (p' :num))))))))
                                ((((/\) :bool->bool->bool)
                                  (((!) :(num->bool)->bool)
                                   (\(p' :num).
                                    ((((==>) :bool->bool->bool)
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((((COND :bool->num->num->num)
                                            ((((=) :num->num->bool)
                                              (p' :num)) (p :num)))
                                           ((((-) :num->num->num)
                                             ((k :num->num) (p' :num)))
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num)))))
                                          ((k :num->num) (p' :num))))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     ((prime :num->bool) (p' :num))))))
                                 ((((=) :num->num->bool)
                                   ((((*) :num->num->num)
                                     ((((EXP) :num->num->num) (p :num))
                                      ((((-) :num->num->num)
                                        ((k :num->num) (p :num)))
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num))))))
                                    (((nproduct :(num->bool)->(num->num)->num)
                                      ((((DELETE) :(num->bool)->num->num->bool)
                                        ((GSPEC :(num->bool)->num->bool)
                                         (\(v :num).
                                          (((?) :(num->bool)->bool)
                                           (\(p' :num).
                                            ((((SETSPEC :num->bool->num->bool)
                                               (v :num))
                                              (((~) :bool->bool)
                                               ((((=) :num->num->bool)
                                                 ((((COND :bool->num->num->num)
                                                    ((((=) :num->num->bool)
                                                      (p' :num))
                                                     (p :num)))
                                                   ((((-) :num->num->num)
                                                     ((k :num->num)
                                                      (p' :num)))
                                                    ((NUMERAL :num->num)
                                                     ((BIT1 :num->num)
                                                      (_0 :num)))))
                                                  ((k :num->num)
                                                   (p' :num))))
                                                ((NUMERAL :num->num)
                                                 (_0 :num)))))
                                             (p' :num))))))) (p :num)))
                                     (\(p' :num).
                                      ((((EXP) :num->num->num)
                                        (p' :num))
                                       ((((COND :bool->num->num->num)
                                          ((((=) :num->num->bool)
                                            (p' :num)) (p :num)))
                                         ((((-) :num->num->num)
                                           ((k :num->num) (p' :num)))
                                          ((NUMERAL :num->num)
                                           ((BIT1 :num->num) (_0 :num)))))
                                        ((k :num->num) (p' :num))))))))
                                  (m :num))))))
                             (((!) :(num->bool)->bool)
                              (\(x :num).
                               ((((=) :num->num->bool)
                                 ((((COND :bool->num->num->num)
                                    ((((=) :num->num->bool) (x :num))
                                     (p :num)))
                                   ((((-) :num->num->num)
                                     ((j :num->num) (x :num)))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))
                                  ((j :num->num) (x :num))))
                                ((((COND :bool->num->num->num)
                                   ((((=) :num->num->bool) (x :num))
                                    (p :num)))
                                  ((((-) :num->num->num)
                                    ((k :num->num) (x :num)))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 ((k :num->num) (x :num))))))))
                           (((!) :(num->bool)->bool)
                            (\(x :num).
                             ((((=) :num->num->bool)
                               ((j :num->num) (x :num)))
                              ((k :num->num) (x :num)))))))) [93]
                        proof
                          assume (p:num) EXP ((k:num->num) (p:num) - 1) *
                                 (nproduct:(num->bool)->(num->num)->num)
                                 ({(p:num) | ~((k:num->num) (p:num) =
                                               0)} DELETE
                                  (p:num))
                                 (\(p:num).
                                      (p:num) EXP (k:num->num) (p:num)) =
                                 (m:num) [94];
                          assume ~((k:num->num) (p:num) = 0) [95];
                          !(x:num).
                              ~(if (x:num) = (p:num)
                                then (j:num->num) (x:num) - 1 = 0
                                else (j:num->num) (x:num) = 0)
                              ==> ~((j:num->num) (x:num) = 0) [96]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),37,41,40,89,88,86,85,92,91,95,94;
                          ((((/\) :bool->bool->bool)
                            ((FINITE :(num->bool)->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((j :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p :num))))))))
                           ((((SUBSET) :(num->bool)->(num->bool)->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p' :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((COND :bool->bool->bool->bool)
                                       ((((=) :num->num->bool)
                                         (p' :num)) (p :num)))
                                      ((((=) :num->num->bool)
                                        ((((-) :num->num->num)
                                          ((j :num->num) (p' :num)))
                                         ((NUMERAL :num->num)
                                          ((BIT1 :num->num) (_0 :num)))))
                                       ((NUMERAL :num->num) (_0 :num))))
                                     ((((=) :num->num->bool)
                                       ((j :num->num) (p' :num)))
                                      ((NUMERAL :num->num) (_0 :num))))))
                                  (p' :num)))))))
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((j :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num)))))))) [97]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUBSET; IN_ELIM_THM]),37,41,40,89,88,86,85,92,91,95,94,96;
                          ?(t:num->bool).
                              (FINITE:(num->bool)->bool) (t:num->bool) /\
                              {(p':num) | ~(if (p':num) = (p:num)
                                            then (j:num->num) (p':num) -
                                                 1 =
                                                 0
                                            else (j:num->num) (p':num) =
                                                 0)} SUBSET
                              (t:num->bool) [98]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{p:num | ~(j p = 0)}")),37,41,40,89,88,86,85,92,91,95,94,97;
                          (FINITE:(num->bool)->bool)
                          {(p':num) | ~(if (p':num) = (p:num)
                                        then (j:num->num) (p':num) - 1 =
                                             0
                                        else (j:num->num) (p':num) = 0)} [99]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),37,41,40,89,88,86,85,92,91,95,94,98;
                          !(p':num).
                              ~(if (p':num) = (p:num)
                                then (j:num->num) (p':num) - 1 = 0
                                else (j:num->num) (p':num) = 0)
                              ==> (prime:num->bool) (p':num) [100]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUB_0]),37,41,40,89,88,86,85,92,91,95,94;
                          !(x:num).
                              (x:num) IN
                              {(p':num) | ~((j:num->num) (p':num) = 0)} DELETE
                              (p:num)
                              ==> (if (x:num) = (p:num)
                                   then (x:num) EXP
                                        ((j:num->num) (x:num) - 1)
                                   else (x:num) EXP
                                        (j:num->num) (x:num)) =
                                  (x:num) EXP (j:num->num) (x:num) [101]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [IN_DELETE; IN_ELIM_THM]),37,41,40,89,88,86,85,92,95,94;
                          ((((/\) :bool->bool->bool)
                            ((FINITE :(num->bool)->bool)
                             ((((DELETE) :(num->bool)->num->num->bool)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p' :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((~) :bool->bool)
                                      ((((=) :num->num->bool)
                                        ((j :num->num) (p' :num)))
                                       ((NUMERAL :num->num) (_0 :num)))))
                                    (p' :num))))))) (p :num))))
                           ((((/\) :bool->bool->bool)
                             ((((=) :(num->bool)->(num->bool)->bool)
                               ((((DELETE) :(num->bool)->num->num->bool)
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p' :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       (((~) :bool->bool)
                                        ((((=) :num->num->bool)
                                          ((j :num->num) (p' :num)))
                                         ((NUMERAL :num->num)
                                          (_0 :num))))) (p' :num)))))))
                                (p :num)))
                              ((((DELETE) :(num->bool)->num->num->bool)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((j :num->num) (p :num)))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     (p :num))))))) (p :num))))
                            (((!) :(num->bool)->bool)
                             (\(x :num).
                              ((((==>) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (x :num))
                                 ((((DELETE) :(num->bool)->num->num->bool)
                                   ((GSPEC :(num->bool)->num->bool)
                                    (\(v :num).
                                     (((?) :(num->bool)->bool)
                                      (\(p' :num).
                                       ((((SETSPEC :num->bool->num->bool)
                                          (v :num))
                                         (((~) :bool->bool)
                                          ((((=) :num->num->bool)
                                            ((j :num->num) (p' :num)))
                                           ((NUMERAL :num->num)
                                            (_0 :num))))) (p' :num)))))))
                                  (p :num))))
                               ((((=) :num->num->bool)
                                 ((\(p' :num).
                                   ((((COND :bool->num->num->num)
                                      ((((=) :num->num->bool)
                                        (p' :num)) (p :num)))
                                     ((((EXP) :num->num->num)
                                       (p' :num))
                                      ((((-) :num->num->num)
                                        ((j :num->num) (p' :num)))
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num))))))
                                    ((((EXP) :num->num->num) (p' :num))
                                     ((j :num->num) (p' :num)))))
                                  (x :num)))
                                ((\(p :num).
                                  ((((EXP) :num->num->num) (p :num))
                                   ((j :num->num) (p :num)))) (x :num)))))))) [102]
                            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FINITE_DELETE])),37,41,40,89,88,86,85,92,95,94,101;
                          (nproduct:(num->bool)->(num->num)->num)
                          ({(p':num) | ~((j:num->num) (p':num) = 0)} DELETE
                           (p:num))
                          (\(p':num).
                               if (p':num) = (p:num)
                               then (p':num) EXP
                                    ((j:num->num) (p':num) - 1)
                               else (p':num) EXP (j:num->num) (p':num)) =
                          (nproduct:(num->bool)->(num->num)->num)
                          ({(p:num) | ~((j:num->num) (p:num) = 0)} DELETE
                           (p:num))
                          (\(p:num). (p:num) EXP (j:num->num) (p:num)) [103]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NPRODUCT_EQ_GEN),37,41,40,89,88,86,85,92,95,94,102;
                          (p:num) EXP ((j:num->num) (p:num) - 1) *
                          (nproduct:(num->bool)->(num->num)->num)
                          ({(p':num) | ~((j:num->num) (p':num) = 0)} DELETE
                           (p:num))
                          (\(p':num).
                               if (p':num) = (p:num)
                               then (p':num) EXP
                                    ((j:num->num) (p':num) - 1)
                               else (p':num) EXP (j:num->num) (p':num)) =
                          (m:num) [104]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> then_ (SUBST1_TAC (SYM th)) AP_TERM_TAC)),37,41,40,89,88,86,85,92,91,95,94,103;
                          !(x:num).
                              ~(if (x:num) = (p:num)
                                then (k:num->num) (x:num) - 1 = 0
                                else (k:num->num) (x:num) = 0)
                              ==> ~((k:num->num) (x:num) = 0) [105]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),37,41,40,89,88,86,85,92,91,95,94;
                          ((((/\) :bool->bool->bool)
                            ((FINITE :(num->bool)->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((k :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p :num))))))))
                           ((((SUBSET) :(num->bool)->(num->bool)->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p' :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((COND :bool->bool->bool->bool)
                                       ((((=) :num->num->bool)
                                         (p' :num)) (p :num)))
                                      ((((=) :num->num->bool)
                                        ((((-) :num->num->num)
                                          ((k :num->num) (p' :num)))
                                         ((NUMERAL :num->num)
                                          ((BIT1 :num->num) (_0 :num)))))
                                       ((NUMERAL :num->num) (_0 :num))))
                                     ((((=) :num->num->bool)
                                       ((k :num->num) (p' :num)))
                                      ((NUMERAL :num->num) (_0 :num))))))
                                  (p' :num)))))))
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((k :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num)))))))) [106]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUBSET; IN_ELIM_THM]),37,41,40,89,88,86,85,92,91,95,94,105;
                          ?(t:num->bool).
                              (FINITE:(num->bool)->bool) (t:num->bool) /\
                              {(p':num) | ~(if (p':num) = (p:num)
                                            then (k:num->num) (p':num) -
                                                 1 =
                                                 0
                                            else (k:num->num) (p':num) =
                                                 0)} SUBSET
                              (t:num->bool) [107]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{p:num | ~(k p = 0)}")),37,41,40,89,88,86,85,92,91,95,94,106;
                          (FINITE:(num->bool)->bool)
                          {(p':num) | ~(if (p':num) = (p:num)
                                        then (k:num->num) (p':num) - 1 =
                                             0
                                        else (k:num->num) (p':num) = 0)} [108]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),37,41,40,89,88,86,85,92,91,95,94,107;
                          !(p':num).
                              ~(if (p':num) = (p:num)
                                then (k:num->num) (p':num) - 1 = 0
                                else (k:num->num) (p':num) = 0)
                              ==> (prime:num->bool) (p':num) [109]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUB_0]),37,41,40,89,88,86,85,92,91,95,94;
                          !(x:num).
                              (x:num) IN
                              {(p':num) | ~((k:num->num) (p':num) = 0)} DELETE
                              (p:num)
                              ==> (if (x:num) = (p:num)
                                   then (x:num) EXP
                                        ((k:num->num) (x:num) - 1)
                                   else (x:num) EXP
                                        (k:num->num) (x:num)) =
                                  (x:num) EXP (k:num->num) (x:num) [110]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [IN_DELETE; IN_ELIM_THM]),37,41,40,89,88,86,85,92,91,95;
                          ((((/\) :bool->bool->bool)
                            ((FINITE :(num->bool)->bool)
                             ((((DELETE) :(num->bool)->num->num->bool)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p' :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((~) :bool->bool)
                                      ((((=) :num->num->bool)
                                        ((k :num->num) (p' :num)))
                                       ((NUMERAL :num->num) (_0 :num)))))
                                    (p' :num))))))) (p :num))))
                           ((((/\) :bool->bool->bool)
                             ((((=) :(num->bool)->(num->bool)->bool)
                               ((((DELETE) :(num->bool)->num->num->bool)
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p' :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       (((~) :bool->bool)
                                        ((((=) :num->num->bool)
                                          ((k :num->num) (p' :num)))
                                         ((NUMERAL :num->num)
                                          (_0 :num))))) (p' :num)))))))
                                (p :num)))
                              ((((DELETE) :(num->bool)->num->num->bool)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((k :num->num) (p :num)))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     (p :num))))))) (p :num))))
                            (((!) :(num->bool)->bool)
                             (\(x :num).
                              ((((==>) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (x :num))
                                 ((((DELETE) :(num->bool)->num->num->bool)
                                   ((GSPEC :(num->bool)->num->bool)
                                    (\(v :num).
                                     (((?) :(num->bool)->bool)
                                      (\(p' :num).
                                       ((((SETSPEC :num->bool->num->bool)
                                          (v :num))
                                         (((~) :bool->bool)
                                          ((((=) :num->num->bool)
                                            ((k :num->num) (p' :num)))
                                           ((NUMERAL :num->num)
                                            (_0 :num))))) (p' :num)))))))
                                  (p :num))))
                               ((((=) :num->num->bool)
                                 ((\(p' :num).
                                   ((((COND :bool->num->num->num)
                                      ((((=) :num->num->bool)
                                        (p' :num)) (p :num)))
                                     ((((EXP) :num->num->num)
                                       (p' :num))
                                      ((((-) :num->num->num)
                                        ((k :num->num) (p' :num)))
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num))))))
                                    ((((EXP) :num->num->num) (p' :num))
                                     ((k :num->num) (p' :num)))))
                                  (x :num)))
                                ((\(p :num).
                                  ((((EXP) :num->num->num) (p :num))
                                   ((k :num->num) (p :num)))) (x :num)))))))) [111]
                            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FINITE_DELETE])),37,41,40,89,88,86,85,92,91,95,110;
                          (nproduct:(num->bool)->(num->num)->num)
                          ({(p':num) | ~((k:num->num) (p':num) = 0)} DELETE
                           (p:num))
                          (\(p':num).
                               if (p':num) = (p:num)
                               then (p':num) EXP
                                    ((k:num->num) (p':num) - 1)
                               else (p':num) EXP (k:num->num) (p':num)) =
                          (nproduct:(num->bool)->(num->num)->num)
                          ({(p:num) | ~((k:num->num) (p:num) = 0)} DELETE
                           (p:num))
                          (\(p:num). (p:num) EXP (k:num->num) (p:num)) [112]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NPRODUCT_EQ_GEN),37,41,40,89,88,86,85,92,91,95,111;
                          (p:num) EXP ((k:num->num) (p:num) - 1) *
                          (nproduct:(num->bool)->(num->num)->num)
                          ({(p':num) | ~((k:num->num) (p':num) = 0)} DELETE
                           (p:num))
                          (\(p':num).
                               if (p':num) = (p:num)
                               then (p':num) EXP
                                    ((k:num->num) (p':num) - 1)
                               else (p':num) EXP (k:num->num) (p':num)) =
                          (m:num) [113]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> then_ (SUBST1_TAC (SYM th)) AP_TERM_TAC)),37,41,40,89,88,86,85,92,91,95,94,112;
                          ((FINITE:(num->bool)->bool)
                           {(p':num) | ~(if (p':num) = (p:num)
                                         then (j:num->num) (p':num) - 1 =
                                              0
                                         else (j:num->num) (p':num) = 0)} /\
                           (!(p':num).
                                ~(if (p':num) = (p:num)
                                  then (j:num->num) (p':num) - 1 = 0
                                  else (j:num->num) (p':num) = 0)
                                ==> (prime:num->bool) (p':num)) /\
                           (p:num) EXP ((j:num->num) (p:num) - 1) *
                           (nproduct:(num->bool)->(num->num)->num)
                           ({(p':num) | ~((j:num->num) (p':num) = 0)} DELETE
                            (p:num))
                           (\(p':num).
                                if (p':num) = (p:num)
                                then (p':num) EXP
                                     ((j:num->num) (p':num) - 1)
                                else (p':num) EXP (j:num->num) (p':num)) =
                           (m:num)) /\
                          (FINITE:(num->bool)->bool)
                          {(p':num) | ~(if (p':num) = (p:num)
                                        then (k:num->num) (p':num) - 1 =
                                             0
                                        else (k:num->num) (p':num) = 0)} /\
                          (!(p':num).
                               ~(if (p':num) = (p:num)
                                 then (k:num->num) (p':num) - 1 = 0
                                 else (k:num->num) (p':num) = 0)
                               ==> (prime:num->bool) (p':num)) /\
                          (p:num) EXP ((k:num->num) (p:num) - 1) *
                          (nproduct:(num->bool)->(num->num)->num)
                          ({(p':num) | ~((k:num->num) (p':num) = 0)} DELETE
                           (p:num))
                          (\(p':num).
                               if (p':num) = (p:num)
                               then (p':num) EXP
                                    ((k:num->num) (p':num) - 1)
                               else (p':num) EXP (k:num->num) (p':num)) =
                          (m:num) [114]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 6 (REPEAT CONJ_TAC),37,41,40,89,88,86,85,92,91,95,94,99,100,104,108,109,113;
                          ((FINITE:(num->bool)->bool)
                           {(p':num) | ~(if (p':num) = (p:num)
                                         then ((=):num->num->bool)
                                              ((j:num->num) (p':num) -
                                               1)
                                         else ((=):num->num->bool)
                                              ((j:num->num) (p':num)))
                                        0} /\
                           (!(p':num).
                                ~(if (p':num) = (p:num)
                                  then ((=):num->num->bool)
                                       ((j:num->num) (p':num) - 1)
                                  else ((=):num->num->bool)
                                       ((j:num->num) (p':num)))
                                 0
                                ==> (prime:num->bool) (p':num)) /\
                           (p:num) EXP ((j:num->num) (p:num) - 1) *
                           (nproduct:(num->bool)->(num->num)->num)
                           ({(p':num) | ~((j:num->num) (p':num) = 0)} DELETE
                            (p:num))
                           (\(p':num).
                                if (p':num) = (p:num)
                                then (p':num) EXP
                                     ((j:num->num) (p':num) - 1)
                                else (p':num) EXP (j:num->num) (p':num)) =
                           (m:num)) /\
                          (FINITE:(num->bool)->bool)
                          {(p':num) | ~(if (p':num) = (p:num)
                                        then ((=):num->num->bool)
                                             ((k:num->num) (p':num) -
                                              1)
                                        else ((=):num->num->bool)
                                             ((k:num->num) (p':num)))
                                       0} /\
                          (!(p':num).
                               ~(if (p':num) = (p:num)
                                 then ((=):num->num->bool)
                                      ((k:num->num) (p':num) - 1)
                                 else ((=):num->num->bool)
                                      ((k:num->num) (p':num)))
                                0
                               ==> (prime:num->bool) (p':num)) /\
                          (p:num) EXP ((k:num->num) (p:num) - 1) *
                          (nproduct:(num->bool)->(num->num)->num)
                          ({(p':num) | ~((k:num->num) (p':num) = 0)} DELETE
                           (p:num))
                          (\(p':num).
                               if (p':num) = (p:num)
                               then (p':num) EXP
                                    ((k:num->num) (p':num) - 1)
                               else (p':num) EXP (k:num->num) (p':num)) =
                          (m:num) [115]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COND_RATOR]),37,41,40,89,88,86,85,92,91,95,94,114;
                          ((FINITE:(num->bool)->bool)
                           {(p':num) | ~((if (p':num) = (p:num)
                                          then (j:num->num) (p':num) -
                                               1
                                          else (j:num->num) (p':num)) =
                                         0)} /\
                           (!(p':num).
                                ~((if (p':num) = (p:num)
                                   then (j:num->num) (p':num) - 1
                                   else (j:num->num) (p':num)) =
                                  0)
                                ==> (prime:num->bool) (p':num)) /\
                           (p:num) EXP ((j:num->num) (p:num) - 1) *
                           (nproduct:(num->bool)->(num->num)->num)
                           ({(p':num) | ~((j:num->num) (p':num) = 0)} DELETE
                            (p:num))
                           (\(p':num).
                                (p':num) EXP
                                (if (p':num) = (p:num)
                                 then (j:num->num) (p':num) - 1
                                 else (j:num->num) (p':num))) =
                           (m:num)) /\
                          (FINITE:(num->bool)->bool)
                          {(p':num) | ~((if (p':num) = (p:num)
                                         then (k:num->num) (p':num) - 1
                                         else (k:num->num) (p':num)) =
                                        0)} /\
                          (!(p':num).
                               ~((if (p':num) = (p:num)
                                  then (k:num->num) (p':num) - 1
                                  else (k:num->num) (p':num)) =
                                 0)
                               ==> (prime:num->bool) (p':num)) /\
                          (p:num) EXP ((k:num->num) (p:num) - 1) *
                          (nproduct:(num->bool)->(num->num)->num)
                          ({(p':num) | ~((k:num->num) (p':num) = 0)} DELETE
                           (p:num))
                          (\(p':num).
                               (p':num) EXP
                               (if (p':num) = (p:num)
                                then (k:num->num) (p':num) - 1
                                else (k:num->num) (p':num))) =
                          (m:num) [116]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COND_RAND]),37,41,40,89,88,86,85,92,91,95,94,115;
                          !(x:num).
                              (if (x:num) = (p:num)
                               then (j:num->num) (x:num) - 1
                               else (j:num->num) (x:num)) =
                              (if (x:num) = (p:num)
                               then (k:num->num) (x:num) - 1
                               else (k:num->num) (x:num))
                              ==> (j:num->num) (x:num) =
                                  (k:num->num) (x:num) [117]
                          proof
                            let x be num;
                            (x:num) = (p:num)
                            ==> (j:num->num) (x:num) - 1 =
                                (if (T:bool)
                                 then (k:num->num) (x:num) - 1
                                 else (k:num->num) (x:num))
                            ==> (j:num->num) (x:num) =
                                (k:num->num) (x:num) [118]
                            proof
                              assume (x:num) = (p:num) [119];
                              ~((k:num->num) (p:num) = 0)
                              ==> ~((j:num->num) (p:num) = 0)
                              ==> (j:num->num) (p:num) - 1 =
                                  (k:num->num) (p:num) - 1
                              ==> (j:num->num) (p:num) =
                                  (k:num->num) (p:num) [120]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),37,41,40,89,88,86,85,91,94,119;
                              (j:num->num) (p:num) - 1 =
                              (k:num->num) (p:num) - 1
                              ==> (j:num->num) (p:num) =
                                  (k:num->num) (p:num) [121]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "~(j(p:num) = 0)"; parse_term "~(k(p:num) = 0)"]),37,41,40,89,88,86,85,92,91,95,94,119,120;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),37,41,40,89,88,86,85,92,91,95,94,119,121;
                            ~((x:num) = (p:num))
                            ==> (j:num->num) (x:num) =
                                (if (F:bool)
                                 then (k:num->num) (x:num) - 1
                                 else (k:num->num) (x:num))
                            ==> (j:num->num) (x:num) =
                                (k:num->num) (x:num) [122]
                            proof
                              assume ~((x:num) = (p:num)) [123];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),37,41,40,89,88,86,85,92,91,95,94,123;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),37,41,40,89,88,86,85,92,91,95,94,118,122;
                          (!(x:num).
                               (if (x:num) = (p:num)
                                then (j:num->num) (x:num) - 1
                                else (j:num->num) (x:num)) =
                               (if (x:num) = (p:num)
                                then (k:num->num) (x:num) - 1
                                else (k:num->num) (x:num)))
                          ==> (!(x:num).
                                   (j:num->num) (x:num) =
                                   (k:num->num) (x:num)) [124]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_FORALL),37,41,40,89,88,86,85,92,91,95,94,117;
                          (((FINITE:(num->bool)->bool)
                            {(p':num) | ~((if (p':num) = (p:num)
                                           then (j:num->num) (p':num) -
                                                1
                                           else (j:num->num) (p':num)) =
                                          0)} /\
                            (!(p':num).
                                 ~((if (p':num) = (p:num)
                                    then (j:num->num) (p':num) - 1
                                    else (j:num->num) (p':num)) =
                                   0)
                                 ==> (prime:num->bool) (p':num)) /\
                            (p:num) EXP ((j:num->num) (p:num) - 1) *
                            (nproduct:(num->bool)->(num->num)->num)
                            ({(p':num) | ~((j:num->num) (p':num) = 0)} DELETE
                             (p:num))
                            (\(p':num).
                                 (p':num) EXP
                                 (if (p':num) = (p:num)
                                  then (j:num->num) (p':num) - 1
                                  else (j:num->num) (p':num))) =
                            (m:num)) /\
                           (FINITE:(num->bool)->bool)
                           {(p':num) | ~((if (p':num) = (p:num)
                                          then (k:num->num) (p':num) -
                                               1
                                          else (k:num->num) (p':num)) =
                                         0)} /\
                           (!(p':num).
                                ~((if (p':num) = (p:num)
                                   then (k:num->num) (p':num) - 1
                                   else (k:num->num) (p':num)) =
                                  0)
                                ==> (prime:num->bool) (p':num)) /\
                           (p:num) EXP ((k:num->num) (p:num) - 1) *
                           (nproduct:(num->bool)->(num->num)->num)
                           ({(p':num) | ~((k:num->num) (p':num) = 0)} DELETE
                            (p:num))
                           (\(p':num).
                                (p':num) EXP
                                (if (p':num) = (p:num)
                                 then (k:num->num) (p':num) - 1
                                 else (k:num->num) (p':num))) =
                           (m:num)
                           ==> (!(x:num).
                                    (if (x:num) = (p:num)
                                     then (j:num->num) (x:num) - 1
                                     else (j:num->num) (x:num)) =
                                    (if (x:num) = (p:num)
                                     then (k:num->num) (x:num) - 1
                                     else (k:num->num) (x:num))))
                          ==> (!(x:num).
                                   (j:num->num) (x:num) =
                                   (k:num->num) (x:num)) [125]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),37,41,40,89,88,86,85,92,91,95,94,116,124;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [SET_RULE
     (parse_term
        "!j k. {q | ~((if q = p then j q else k q) = 0)} DELETE p =\n          {q | ~(k q = 0)} DELETE p")]),37,41,40,89,88,86,85,92,91,95,94,125;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),37,41,40,89,88,86,85,92,91,93;
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((j :num->num) (p :num)))
                            ((NUMERAL :num->num) (_0 :num)))))
                         ((((=) :num->num->bool)
                           ((((*) :num->num->num)
                             ((((EXP) :num->num->num) (p :num))
                              ((((-) :num->num->num)
                                ((j :num->num) (p :num)))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))))
                            (((nproduct :(num->bool)->(num->num)->num)
                              ((((DELETE) :(num->bool)->num->num->bool)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((j :num->num) (p :num)))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     (p :num))))))) (p :num)))
                             (\(p :num).
                              ((((EXP) :num->num->num) (p :num))
                               ((j :num->num) (p :num))))))) (m :num))))
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((k :num->num) (p :num)))
                             ((NUMERAL :num->num) (_0 :num)))))
                          ((((=) :num->num->bool)
                            ((((*) :num->num->num)
                              ((((EXP) :num->num->num) (p :num))
                               ((((-) :num->num->num)
                                 ((k :num->num) (p :num)))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             (((nproduct :(num->bool)->(num->num)->num)
                               ((((DELETE) :(num->bool)->num->num->bool)
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       (((~) :bool->bool)
                                        ((((=) :num->num->bool)
                                          ((k :num->num) (p :num)))
                                         ((NUMERAL :num->num)
                                          (_0 :num))))) (p :num)))))))
                                (p :num)))
                              (\(p :num).
                               ((((EXP) :num->num->num) (p :num))
                                ((k :num->num) (p :num))))))) (m :num))))
                        ((((==>) :bool->bool->bool)
                          ((((==>) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((((/\) :bool->bool->bool)
                                ((FINITE :(num->bool)->bool)
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p' :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       (((~) :bool->bool)
                                        ((((=) :num->num->bool)
                                          ((((COND :bool->num->num->num)
                                             ((((=) :num->num->bool)
                                               (p' :num)) (p :num)))
                                            ((((-) :num->num->num)
                                              ((j :num->num) (p' :num)))
                                             ((NUMERAL :num->num)
                                              ((BIT1 :num->num)
                                               (_0 :num)))))
                                           ((j :num->num) (p' :num))))
                                         ((NUMERAL :num->num)
                                          (_0 :num))))) (p' :num))))))))
                               ((((/\) :bool->bool->bool)
                                 (((!) :(num->bool)->bool)
                                  (\(p' :num).
                                   ((((==>) :bool->bool->bool)
                                     (((~) :bool->bool)
                                      ((((=) :num->num->bool)
                                        ((((COND :bool->num->num->num)
                                           ((((=) :num->num->bool)
                                             (p' :num)) (p :num)))
                                          ((((-) :num->num->num)
                                            ((j :num->num) (p' :num)))
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))))
                                         ((j :num->num) (p' :num))))
                                       ((NUMERAL :num->num) (_0 :num)))))
                                    ((prime :num->bool) (p' :num))))))
                                ((((=) :num->num->bool)
                                  ((((*) :num->num->num)
                                    ((((EXP) :num->num->num) (p :num))
                                     ((((-) :num->num->num)
                                       ((j :num->num) (p :num)))
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))
                                   (((nproduct :(num->bool)->(num->num)->num)
                                     ((((DELETE) :(num->bool)->num->num->bool)
                                       ((GSPEC :(num->bool)->num->bool)
                                        (\(v :num).
                                         (((?) :(num->bool)->bool)
                                          (\(p' :num).
                                           ((((SETSPEC :num->bool->num->bool)
                                              (v :num))
                                             (((~) :bool->bool)
                                              ((((=) :num->num->bool)
                                                ((((COND :bool->num->num->num)
                                                   ((((=) :num->num->bool)
                                                     (p' :num))
                                                    (p :num)))
                                                  ((((-) :num->num->num)
                                                    ((j :num->num)
                                                     (p' :num)))
                                                   ((NUMERAL :num->num)
                                                    ((BIT1 :num->num)
                                                     (_0 :num)))))
                                                 ((j :num->num)
                                                  (p' :num))))
                                               ((NUMERAL :num->num)
                                                (_0 :num)))))
                                            (p' :num))))))) (p :num)))
                                    (\(p' :num).
                                     ((((EXP) :num->num->num)
                                       (p' :num))
                                      ((((COND :bool->num->num->num)
                                         ((((=) :num->num->bool)
                                           (p' :num)) (p :num)))
                                        ((((-) :num->num->num)
                                          ((j :num->num) (p' :num)))
                                         ((NUMERAL :num->num)
                                          ((BIT1 :num->num) (_0 :num)))))
                                       ((j :num->num) (p' :num))))))))
                                 (m :num)))))
                             ((((/\) :bool->bool->bool)
                               ((FINITE :(num->bool)->bool)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p' :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((((COND :bool->num->num->num)
                                            ((((=) :num->num->bool)
                                              (p' :num)) (p :num)))
                                           ((((-) :num->num->num)
                                             ((k :num->num) (p' :num)))
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num)))))
                                          ((k :num->num) (p' :num))))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     (p' :num))))))))
                              ((((/\) :bool->bool->bool)
                                (((!) :(num->bool)->bool)
                                 (\(p' :num).
                                  ((((==>) :bool->bool->bool)
                                    (((~) :bool->bool)
                                     ((((=) :num->num->bool)
                                       ((((COND :bool->num->num->num)
                                          ((((=) :num->num->bool)
                                            (p' :num)) (p :num)))
                                         ((((-) :num->num->num)
                                           ((k :num->num) (p' :num)))
                                          ((NUMERAL :num->num)
                                           ((BIT1 :num->num) (_0 :num)))))
                                        ((k :num->num) (p' :num))))
                                      ((NUMERAL :num->num) (_0 :num)))))
                                   ((prime :num->bool) (p' :num))))))
                               ((((=) :num->num->bool)
                                 ((((*) :num->num->num)
                                   ((((EXP) :num->num->num) (p :num))
                                    ((((-) :num->num->num)
                                      ((k :num->num) (p :num)))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  (((nproduct :(num->bool)->(num->num)->num)
                                    ((((DELETE) :(num->bool)->num->num->bool)
                                      ((GSPEC :(num->bool)->num->bool)
                                       (\(v :num).
                                        (((?) :(num->bool)->bool)
                                         (\(p' :num).
                                          ((((SETSPEC :num->bool->num->bool)
                                             (v :num))
                                            (((~) :bool->bool)
                                             ((((=) :num->num->bool)
                                               ((((COND :bool->num->num->num)
                                                  ((((=) :num->num->bool)
                                                    (p' :num))
                                                   (p :num)))
                                                 ((((-) :num->num->num)
                                                   ((k :num->num)
                                                    (p' :num)))
                                                  ((NUMERAL :num->num)
                                                   ((BIT1 :num->num)
                                                    (_0 :num)))))
                                                ((k :num->num)
                                                 (p' :num))))
                                              ((NUMERAL :num->num)
                                               (_0 :num))))) (p' :num)))))))
                                     (p :num)))
                                   (\(p' :num).
                                    ((((EXP) :num->num->num) (p' :num))
                                     ((((COND :bool->num->num->num)
                                        ((((=) :num->num->bool)
                                          (p' :num)) (p :num)))
                                       ((((-) :num->num->num)
                                         ((k :num->num) (p' :num)))
                                        ((NUMERAL :num->num)
                                         ((BIT1 :num->num) (_0 :num)))))
                                      ((k :num->num) (p' :num))))))))
                                (m :num))))))
                           (((!) :(num->bool)->bool)
                            (\(x :num).
                             ((((=) :num->num->bool)
                               ((((COND :bool->num->num->num)
                                  ((((=) :num->num->bool) (x :num))
                                   (p :num)))
                                 ((((-) :num->num->num)
                                   ((j :num->num) (x :num)))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                ((j :num->num) (x :num))))
                              ((((COND :bool->num->num->num)
                                 ((((=) :num->num->bool) (x :num))
                                  (p :num)))
                                ((((-) :num->num->num)
                                  ((k :num->num) (x :num)))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               ((k :num->num) (x :num))))))))
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           ((((=) :num->num->bool)
                             ((j :num->num) (x :num)))
                            ((k :num->num) (x :num)))))))) [126]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),37,41,40,89,88,86,85,90;
                      ((((==>) :bool->bool->bool)
                        ((((==>) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((prime :num->bool) (p :num)))
                           ((((/\) :bool->bool->bool)
                             ((FINITE :(num->bool)->bool)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    (((~) :bool->bool)
                                     ((((=) :num->num->bool)
                                       ((j :num->num) (p :num)))
                                      ((NUMERAL :num->num) (_0 :num)))))
                                   (p :num))))))))
                            (((!) :(num->bool)->bool)
                             (\(x :num).
                              ((((==>) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (x :num))
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       (((~) :bool->bool)
                                        ((((=) :num->num->bool)
                                          ((j :num->num) (p :num)))
                                         ((NUMERAL :num->num)
                                          (_0 :num))))) (p :num))))))))
                               ((prime :num->bool) (x :num))))))))
                         ((((/\) :bool->bool->bool)
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((j :num->num) (p :num)))
                             ((NUMERAL :num->num) (_0 :num)))))
                          ((((=) :num->num->bool)
                            ((((*) :num->num->num)
                              ((((EXP) :num->num->num) (p :num))
                               ((((-) :num->num->num)
                                 ((j :num->num) (p :num)))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))
                             (((nproduct :(num->bool)->(num->num)->num)
                               ((((DELETE) :(num->bool)->num->num->bool)
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       (((~) :bool->bool)
                                        ((((=) :num->num->bool)
                                          ((j :num->num) (p :num)))
                                         ((NUMERAL :num->num)
                                          (_0 :num))))) (p :num)))))))
                                (p :num)))
                              (\(p :num).
                               ((((EXP) :num->num->num) (p :num))
                                ((j :num->num) (p :num))))))) (m :num)))))
                       ((((==>) :bool->bool->bool)
                         ((((==>) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             ((prime :num->bool) (p :num)))
                            ((((/\) :bool->bool->bool)
                              ((FINITE :(num->bool)->bool)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((~) :bool->bool)
                                      ((((=) :num->num->bool)
                                        ((k :num->num) (p :num)))
                                       ((NUMERAL :num->num) (_0 :num)))))
                                    (p :num))))))))
                             (((!) :(num->bool)->bool)
                              (\(x :num).
                               ((((==>) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (x :num))
                                  ((GSPEC :(num->bool)->num->bool)
                                   (\(v :num).
                                    (((?) :(num->bool)->bool)
                                     (\(p :num).
                                      ((((SETSPEC :num->bool->num->bool)
                                         (v :num))
                                        (((~) :bool->bool)
                                         ((((=) :num->num->bool)
                                           ((k :num->num) (p :num)))
                                          ((NUMERAL :num->num)
                                           (_0 :num))))) (p :num))))))))
                                ((prime :num->bool) (x :num))))))))
                          ((((/\) :bool->bool->bool)
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((k :num->num) (p :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           ((((=) :num->num->bool)
                             ((((*) :num->num->num)
                               ((((EXP) :num->num->num) (p :num))
                                ((((-) :num->num->num)
                                  ((k :num->num) (p :num)))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((((DELETE) :(num->bool)->num->num->bool)
                                  ((GSPEC :(num->bool)->num->bool)
                                   (\(v :num).
                                    (((?) :(num->bool)->bool)
                                     (\(p :num).
                                      ((((SETSPEC :num->bool->num->bool)
                                         (v :num))
                                        (((~) :bool->bool)
                                         ((((=) :num->num->bool)
                                           ((k :num->num) (p :num)))
                                          ((NUMERAL :num->num)
                                           (_0 :num))))) (p :num)))))))
                                 (p :num)))
                               (\(p :num).
                                ((((EXP) :num->num->num) (p :num))
                                 ((k :num->num) (p :num)))))))
                            (m :num)))))
                        ((((==>) :bool->bool->bool)
                          ((((==>) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((((/\) :bool->bool->bool)
                                ((FINITE :(num->bool)->bool)
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p' :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       (((~) :bool->bool)
                                        ((((=) :num->num->bool)
                                          ((((COND :bool->num->num->num)
                                             ((((=) :num->num->bool)
                                               (p' :num)) (p :num)))
                                            ((((-) :num->num->num)
                                              ((j :num->num) (p' :num)))
                                             ((NUMERAL :num->num)
                                              ((BIT1 :num->num)
                                               (_0 :num)))))
                                           ((j :num->num) (p' :num))))
                                         ((NUMERAL :num->num)
                                          (_0 :num))))) (p' :num))))))))
                               ((((/\) :bool->bool->bool)
                                 (((!) :(num->bool)->bool)
                                  (\(p' :num).
                                   ((((==>) :bool->bool->bool)
                                     (((~) :bool->bool)
                                      ((((=) :num->num->bool)
                                        ((((COND :bool->num->num->num)
                                           ((((=) :num->num->bool)
                                             (p' :num)) (p :num)))
                                          ((((-) :num->num->num)
                                            ((j :num->num) (p' :num)))
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))))
                                         ((j :num->num) (p' :num))))
                                       ((NUMERAL :num->num) (_0 :num)))))
                                    ((prime :num->bool) (p' :num))))))
                                ((((=) :num->num->bool)
                                  ((((*) :num->num->num)
                                    ((((EXP) :num->num->num) (p :num))
                                     ((((-) :num->num->num)
                                       ((j :num->num) (p :num)))
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))
                                   (((nproduct :(num->bool)->(num->num)->num)
                                     ((((DELETE) :(num->bool)->num->num->bool)
                                       ((GSPEC :(num->bool)->num->bool)
                                        (\(v :num).
                                         (((?) :(num->bool)->bool)
                                          (\(p' :num).
                                           ((((SETSPEC :num->bool->num->bool)
                                              (v :num))
                                             (((~) :bool->bool)
                                              ((((=) :num->num->bool)
                                                ((((COND :bool->num->num->num)
                                                   ((((=) :num->num->bool)
                                                     (p' :num))
                                                    (p :num)))
                                                  ((((-) :num->num->num)
                                                    ((j :num->num)
                                                     (p' :num)))
                                                   ((NUMERAL :num->num)
                                                    ((BIT1 :num->num)
                                                     (_0 :num)))))
                                                 ((j :num->num)
                                                  (p' :num))))
                                               ((NUMERAL :num->num)
                                                (_0 :num)))))
                                            (p' :num))))))) (p :num)))
                                    (\(p' :num).
                                     ((((EXP) :num->num->num)
                                       (p' :num))
                                      ((((COND :bool->num->num->num)
                                         ((((=) :num->num->bool)
                                           (p' :num)) (p :num)))
                                        ((((-) :num->num->num)
                                          ((j :num->num) (p' :num)))
                                         ((NUMERAL :num->num)
                                          ((BIT1 :num->num) (_0 :num)))))
                                       ((j :num->num) (p' :num))))))))
                                 (m :num)))))
                             ((((/\) :bool->bool->bool)
                               ((FINITE :(num->bool)->bool)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p' :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((((COND :bool->num->num->num)
                                            ((((=) :num->num->bool)
                                              (p' :num)) (p :num)))
                                           ((((-) :num->num->num)
                                             ((k :num->num) (p' :num)))
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num)))))
                                          ((k :num->num) (p' :num))))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     (p' :num))))))))
                              ((((/\) :bool->bool->bool)
                                (((!) :(num->bool)->bool)
                                 (\(p' :num).
                                  ((((==>) :bool->bool->bool)
                                    (((~) :bool->bool)
                                     ((((=) :num->num->bool)
                                       ((((COND :bool->num->num->num)
                                          ((((=) :num->num->bool)
                                            (p' :num)) (p :num)))
                                         ((((-) :num->num->num)
                                           ((k :num->num) (p' :num)))
                                          ((NUMERAL :num->num)
                                           ((BIT1 :num->num) (_0 :num)))))
                                        ((k :num->num) (p' :num))))
                                      ((NUMERAL :num->num) (_0 :num)))))
                                   ((prime :num->bool) (p' :num))))))
                               ((((=) :num->num->bool)
                                 ((((*) :num->num->num)
                                   ((((EXP) :num->num->num) (p :num))
                                    ((((-) :num->num->num)
                                      ((k :num->num) (p :num)))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  (((nproduct :(num->bool)->(num->num)->num)
                                    ((((DELETE) :(num->bool)->num->num->bool)
                                      ((GSPEC :(num->bool)->num->bool)
                                       (\(v :num).
                                        (((?) :(num->bool)->bool)
                                         (\(p' :num).
                                          ((((SETSPEC :num->bool->num->bool)
                                             (v :num))
                                            (((~) :bool->bool)
                                             ((((=) :num->num->bool)
                                               ((((COND :bool->num->num->num)
                                                  ((((=) :num->num->bool)
                                                    (p' :num))
                                                   (p :num)))
                                                 ((((-) :num->num->num)
                                                   ((k :num->num)
                                                    (p' :num)))
                                                  ((NUMERAL :num->num)
                                                   ((BIT1 :num->num)
                                                    (_0 :num)))))
                                                ((k :num->num)
                                                 (p' :num))))
                                              ((NUMERAL :num->num)
                                               (_0 :num))))) (p' :num)))))))
                                     (p :num)))
                                   (\(p' :num).
                                    ((((EXP) :num->num->num) (p' :num))
                                     ((((COND :bool->num->num->num)
                                        ((((=) :num->num->bool)
                                          (p' :num)) (p :num)))
                                       ((((-) :num->num->num)
                                         ((k :num->num) (p' :num)))
                                        ((NUMERAL :num->num)
                                         ((BIT1 :num->num) (_0 :num)))))
                                      ((k :num->num) (p' :num))))))))
                                (m :num))))))
                           (((!) :(num->bool)->bool)
                            (\(x :num).
                             ((((=) :num->num->bool)
                               ((((COND :bool->num->num->num)
                                  ((((=) :num->num->bool) (x :num))
                                   (p :num)))
                                 ((((-) :num->num->num)
                                   ((j :num->num) (x :num)))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                ((j :num->num) (x :num))))
                              ((((COND :bool->num->num->num)
                                 ((((=) :num->num->bool) (x :num))
                                  (p :num)))
                                ((((-) :num->num->num)
                                  ((k :num->num) (x :num)))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               ((k :num->num) (x :num))))))))
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           ((((=) :num->num->bool)
                             ((j :num->num) (x :num)))
                            ((k :num->num) (x :num)))))))) [127]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM]),37,41,40,89,88,86,85,126;
                      ((((==>) :bool->bool->bool)
                        ((((==>) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((FINITE :(num->bool)->bool)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p' :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((~) :bool->bool)
                                      ((((=) :num->num->bool)
                                        ((((COND :bool->num->num->num)
                                           ((((=) :num->num->bool)
                                             (p' :num)) (p :num)))
                                          ((((-) :num->num->num)
                                            ((j :num->num) (p' :num)))
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))))
                                         ((j :num->num) (p' :num))))
                                       ((NUMERAL :num->num) (_0 :num)))))
                                    (p' :num))))))))
                             ((((/\) :bool->bool->bool)
                               (((!) :(num->bool)->bool)
                                (\(p' :num).
                                 ((((==>) :bool->bool->bool)
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((((COND :bool->num->num->num)
                                         ((((=) :num->num->bool)
                                           (p' :num)) (p :num)))
                                        ((((-) :num->num->num)
                                          ((j :num->num) (p' :num)))
                                         ((NUMERAL :num->num)
                                          ((BIT1 :num->num) (_0 :num)))))
                                       ((j :num->num) (p' :num))))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  ((prime :num->bool) (p' :num))))))
                              ((((=) :num->num->bool)
                                ((((*) :num->num->num)
                                  ((((EXP) :num->num->num) (p :num))
                                   ((((-) :num->num->num)
                                     ((j :num->num) (p :num)))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 (((nproduct :(num->bool)->(num->num)->num)
                                   ((((DELETE) :(num->bool)->num->num->bool)
                                     ((GSPEC :(num->bool)->num->bool)
                                      (\(v :num).
                                       (((?) :(num->bool)->bool)
                                        (\(p' :num).
                                         ((((SETSPEC :num->bool->num->bool)
                                            (v :num))
                                           (((~) :bool->bool)
                                            ((((=) :num->num->bool)
                                              ((((COND :bool->num->num->num)
                                                 ((((=) :num->num->bool)
                                                   (p' :num)) (p :num)))
                                                ((((-) :num->num->num)
                                                  ((j :num->num)
                                                   (p' :num)))
                                                 ((NUMERAL :num->num)
                                                  ((BIT1 :num->num)
                                                   (_0 :num)))))
                                               ((j :num->num)
                                                (p' :num))))
                                             ((NUMERAL :num->num)
                                              (_0 :num))))) (p' :num)))))))
                                    (p :num)))
                                  (\(p' :num).
                                   ((((EXP) :num->num->num) (p' :num))
                                    ((((COND :bool->num->num->num)
                                       ((((=) :num->num->bool)
                                         (p' :num)) (p :num)))
                                      ((((-) :num->num->num)
                                        ((j :num->num) (p' :num)))
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num)))))
                                     ((j :num->num) (p' :num))))))))
                               (m :num)))))
                           ((((/\) :bool->bool->bool)
                             ((FINITE :(num->bool)->bool)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p' :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    (((~) :bool->bool)
                                     ((((=) :num->num->bool)
                                       ((((COND :bool->num->num->num)
                                          ((((=) :num->num->bool)
                                            (p' :num)) (p :num)))
                                         ((((-) :num->num->num)
                                           ((k :num->num) (p' :num)))
                                          ((NUMERAL :num->num)
                                           ((BIT1 :num->num) (_0 :num)))))
                                        ((k :num->num) (p' :num))))
                                      ((NUMERAL :num->num) (_0 :num)))))
                                   (p' :num))))))))
                            ((((/\) :bool->bool->bool)
                              (((!) :(num->bool)->bool)
                               (\(p' :num).
                                ((((==>) :bool->bool->bool)
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((((COND :bool->num->num->num)
                                        ((((=) :num->num->bool)
                                          (p' :num)) (p :num)))
                                       ((((-) :num->num->num)
                                         ((k :num->num) (p' :num)))
                                        ((NUMERAL :num->num)
                                         ((BIT1 :num->num) (_0 :num)))))
                                      ((k :num->num) (p' :num))))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 ((prime :num->bool) (p' :num))))))
                             ((((=) :num->num->bool)
                               ((((*) :num->num->num)
                                 ((((EXP) :num->num->num) (p :num))
                                  ((((-) :num->num->num)
                                    ((k :num->num) (p :num)))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))
                                (((nproduct :(num->bool)->(num->num)->num)
                                  ((((DELETE) :(num->bool)->num->num->bool)
                                    ((GSPEC :(num->bool)->num->bool)
                                     (\(v :num).
                                      (((?) :(num->bool)->bool)
                                       (\(p' :num).
                                        ((((SETSPEC :num->bool->num->bool)
                                           (v :num))
                                          (((~) :bool->bool)
                                           ((((=) :num->num->bool)
                                             ((((COND :bool->num->num->num)
                                                ((((=) :num->num->bool)
                                                  (p' :num)) (p :num)))
                                               ((((-) :num->num->num)
                                                 ((k :num->num)
                                                  (p' :num)))
                                                ((NUMERAL :num->num)
                                                 ((BIT1 :num->num)
                                                  (_0 :num)))))
                                              ((k :num->num) (p' :num))))
                                            ((NUMERAL :num->num)
                                             (_0 :num))))) (p' :num)))))))
                                   (p :num)))
                                 (\(p' :num).
                                  ((((EXP) :num->num->num) (p' :num))
                                   ((((COND :bool->num->num->num)
                                      ((((=) :num->num->bool)
                                        (p' :num)) (p :num)))
                                     ((((-) :num->num->num)
                                       ((k :num->num) (p' :num)))
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num)))))
                                    ((k :num->num) (p' :num))))))))
                              (m :num))))))
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           ((((=) :num->num->bool)
                             ((((COND :bool->num->num->num)
                                ((((=) :num->num->bool) (x :num))
                                 (p :num)))
                               ((((-) :num->num->num)
                                 ((j :num->num) (x :num)))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              ((j :num->num) (x :num))))
                            ((((COND :bool->num->num->num)
                               ((((=) :num->num->bool) (x :num))
                                (p :num)))
                              ((((-) :num->num->num)
                                ((k :num->num) (x :num)))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             ((k :num->num) (x :num))))))))
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((=) :num->num->bool)
                           ((j :num->num) (x :num)))
                          ((k :num->num) (x :num)))))) [128]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP NPRODUCT_CANCEL_PRIME)))),37,41,40,89,88,87,86,85,84,127;
                      ((((==>) :bool->bool->bool)
                        ((((==>) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((FINITE :(num->bool)->bool)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p' :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((~) :bool->bool)
                                      ((((=) :num->num->bool)
                                        ((\(i :num).
                                          ((((COND :bool->num->num->num)
                                             ((((=) :num->num->bool)
                                               (i :num)) (p :num)))
                                            ((((-) :num->num->num)
                                              ((j :num->num) (i :num)))
                                             ((NUMERAL :num->num)
                                              ((BIT1 :num->num)
                                               (_0 :num)))))
                                           ((j :num->num) (i :num))))
                                         (p' :num)))
                                       ((NUMERAL :num->num) (_0 :num)))))
                                    (p' :num))))))))
                             ((((/\) :bool->bool->bool)
                               (((!) :(num->bool)->bool)
                                (\(p' :num).
                                 ((((==>) :bool->bool->bool)
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((\(i :num).
                                        ((((COND :bool->num->num->num)
                                           ((((=) :num->num->bool)
                                             (i :num)) (p :num)))
                                          ((((-) :num->num->num)
                                            ((j :num->num) (i :num)))
                                           ((NUMERAL :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))))
                                         ((j :num->num) (i :num))))
                                       (p' :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  ((prime :num->bool) (p' :num))))))
                              ((((=) :num->num->bool)
                                ((((*) :num->num->num)
                                  ((((EXP) :num->num->num) (p :num))
                                   ((\(i :num).
                                     ((((COND :bool->num->num->num)
                                        ((((=) :num->num->bool)
                                          (i :num)) (p :num)))
                                       ((((-) :num->num->num)
                                         ((j :num->num) (i :num)))
                                        ((NUMERAL :num->num)
                                         ((BIT1 :num->num) (_0 :num)))))
                                      ((j :num->num) (i :num))))
                                    (p :num))))
                                 (((nproduct :(num->bool)->(num->num)->num)
                                   ((((DELETE) :(num->bool)->num->num->bool)
                                     ((GSPEC :(num->bool)->num->bool)
                                      (\(v :num).
                                       (((?) :(num->bool)->bool)
                                        (\(p' :num).
                                         ((((SETSPEC :num->bool->num->bool)
                                            (v :num))
                                           (((~) :bool->bool)
                                            ((((=) :num->num->bool)
                                              ((\(i :num).
                                                ((((COND :bool->num->num->num)
                                                   ((((=) :num->num->bool)
                                                     (i :num))
                                                    (p :num)))
                                                  ((((-) :num->num->num)
                                                    ((j :num->num)
                                                     (i :num)))
                                                   ((NUMERAL :num->num)
                                                    ((BIT1 :num->num)
                                                     (_0 :num)))))
                                                 ((j :num->num)
                                                  (i :num))))
                                               (p' :num)))
                                             ((NUMERAL :num->num)
                                              (_0 :num))))) (p' :num)))))))
                                    (p :num)))
                                  (\(p' :num).
                                   ((((EXP) :num->num->num) (p' :num))
                                    ((\(i :num).
                                      ((((COND :bool->num->num->num)
                                         ((((=) :num->num->bool)
                                           (i :num)) (p :num)))
                                        ((((-) :num->num->num)
                                          ((j :num->num) (i :num)))
                                         ((NUMERAL :num->num)
                                          ((BIT1 :num->num) (_0 :num)))))
                                       ((j :num->num) (i :num))))
                                     (p' :num))))))) (m :num)))))
                           ((((/\) :bool->bool->bool)
                             ((FINITE :(num->bool)->bool)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p' :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    (((~) :bool->bool)
                                     ((((=) :num->num->bool)
                                       ((\(i :num).
                                         ((((COND :bool->num->num->num)
                                            ((((=) :num->num->bool)
                                              (i :num)) (p :num)))
                                           ((((-) :num->num->num)
                                             ((k :num->num) (i :num)))
                                            ((NUMERAL :num->num)
                                             ((BIT1 :num->num)
                                              (_0 :num)))))
                                          ((k :num->num) (i :num))))
                                        (p' :num)))
                                      ((NUMERAL :num->num) (_0 :num)))))
                                   (p' :num))))))))
                            ((((/\) :bool->bool->bool)
                              (((!) :(num->bool)->bool)
                               (\(p' :num).
                                ((((==>) :bool->bool->bool)
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((\(i :num).
                                       ((((COND :bool->num->num->num)
                                          ((((=) :num->num->bool)
                                            (i :num)) (p :num)))
                                         ((((-) :num->num->num)
                                           ((k :num->num) (i :num)))
                                          ((NUMERAL :num->num)
                                           ((BIT1 :num->num) (_0 :num)))))
                                        ((k :num->num) (i :num))))
                                      (p' :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 ((prime :num->bool) (p' :num))))))
                             ((((=) :num->num->bool)
                               ((((*) :num->num->num)
                                 ((((EXP) :num->num->num) (p :num))
                                  ((\(i :num).
                                    ((((COND :bool->num->num->num)
                                       ((((=) :num->num->bool)
                                         (i :num)) (p :num)))
                                      ((((-) :num->num->num)
                                        ((k :num->num) (i :num)))
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num)))))
                                     ((k :num->num) (i :num))))
                                   (p :num))))
                                (((nproduct :(num->bool)->(num->num)->num)
                                  ((((DELETE) :(num->bool)->num->num->bool)
                                    ((GSPEC :(num->bool)->num->bool)
                                     (\(v :num).
                                      (((?) :(num->bool)->bool)
                                       (\(p' :num).
                                        ((((SETSPEC :num->bool->num->bool)
                                           (v :num))
                                          (((~) :bool->bool)
                                           ((((=) :num->num->bool)
                                             ((\(i :num).
                                               ((((COND :bool->num->num->num)
                                                  ((((=) :num->num->bool)
                                                    (i :num)) (p :num)))
                                                 ((((-) :num->num->num)
                                                   ((k :num->num)
                                                    (i :num)))
                                                  ((NUMERAL :num->num)
                                                   ((BIT1 :num->num)
                                                    (_0 :num)))))
                                                ((k :num->num)
                                                 (i :num)))) (p' :num)))
                                            ((NUMERAL :num->num)
                                             (_0 :num))))) (p' :num)))))))
                                   (p :num)))
                                 (\(p' :num).
                                  ((((EXP) :num->num->num) (p' :num))
                                   ((\(i :num).
                                     ((((COND :bool->num->num->num)
                                        ((((=) :num->num->bool)
                                          (i :num)) (p :num)))
                                       ((((-) :num->num->num)
                                         ((k :num->num) (i :num)))
                                        ((NUMERAL :num->num)
                                         ((BIT1 :num->num) (_0 :num)))))
                                      ((k :num->num) (i :num))))
                                    (p' :num))))))) (m :num))))))
                         (((!) :(num->bool)->bool)
                          (\(x :num).
                           ((((=) :num->num->bool)
                             ((\(i :num).
                               ((((COND :bool->num->num->num)
                                  ((((=) :num->num->bool) (i :num))
                                   (p :num)))
                                 ((((-) :num->num->num)
                                   ((j :num->num) (i :num)))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                ((j :num->num) (i :num)))) (x :num)))
                            ((\(i :num).
                              ((((COND :bool->num->num->num)
                                 ((((=) :num->num->bool) (i :num))
                                  (p :num)))
                                ((((-) :num->num->num)
                                  ((k :num->num) (i :num)))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               ((k :num->num) (i :num)))) (x :num)))))))
                       (((!) :(num->bool)->bool)
                        (\(x :num).
                         ((((=) :num->num->bool)
                           ((j :num->num) (x :num)))
                          ((k :num->num) (x :num)))))) [129]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),37,41,40,89,88,87,86,85,84,128;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term "\\i:num. if i = p then j(i) - 1 else j(i)";
        parse_term "\\i:num. if i = p then k(i) - 1 else k(i)"]))),37,41,40,81,89,88,87,86,85,84,129;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),37,41,40,81,83;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "j:num->num"; parse_term "k:num->num"]),37,41,40,81,82;
                ((((==>) :bool->bool->bool)
                  (((!) :((num->num)->bool)->bool)
                   (\(i :num->num).
                    (((!) :((num->num)->bool)->bool)
                     (\(x' :num->num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((FINITE :(num->bool)->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((i :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p :num))))))))
                           ((((/\) :bool->bool->bool)
                             (((!) :(num->bool)->bool)
                              (\(p :num).
                               ((((==>) :bool->bool->bool)
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((i :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                ((prime :num->bool) (p :num))))))
                            ((((=) :num->num->bool)
                              ((((*) :num->num->num)
                                ((((EXP) :num->num->num) (p :num))
                                 ((i :num->num) (p :num))))
                               (((nproduct :(num->bool)->(num->num)->num)
                                 ((((DELETE) :(num->bool)->num->num->bool)
                                   ((GSPEC :(num->bool)->num->bool)
                                    (\(v :num).
                                     (((?) :(num->bool)->bool)
                                      (\(p :num).
                                       ((((SETSPEC :num->bool->num->bool)
                                          (v :num))
                                         (((~) :bool->bool)
                                          ((((=) :num->num->bool)
                                            ((i :num->num) (p :num)))
                                           ((NUMERAL :num->num)
                                            (_0 :num))))) (p :num)))))))
                                  (p :num)))
                                (\(p :num).
                                 ((((EXP) :num->num->num) (p :num))
                                  ((i :num->num) (p :num)))))))
                             (m :num)))))
                         ((((/\) :bool->bool->bool)
                           ((FINITE :(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((x' :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num))))))))
                          ((((/\) :bool->bool->bool)
                            (((!) :(num->bool)->bool)
                             (\(p :num).
                              ((((==>) :bool->bool->bool)
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((x' :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               ((prime :num->bool) (p :num))))))
                           ((((=) :num->num->bool)
                             ((((*) :num->num->num)
                               ((((EXP) :num->num->num) (p :num))
                                ((x' :num->num) (p :num))))
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((((DELETE) :(num->bool)->num->num->bool)
                                  ((GSPEC :(num->bool)->num->bool)
                                   (\(v :num).
                                    (((?) :(num->bool)->bool)
                                     (\(p :num).
                                      ((((SETSPEC :num->bool->num->bool)
                                         (v :num))
                                        (((~) :bool->bool)
                                         ((((=) :num->num->bool)
                                           ((x' :num->num) (p :num)))
                                          ((NUMERAL :num->num)
                                           (_0 :num))))) (p :num)))))))
                                 (p :num)))
                               (\(p :num).
                                ((((EXP) :num->num->num) (p :num))
                                 ((x' :num->num) (p :num)))))))
                            (m :num))))))
                       ((((=) :(num->num)->(num->num)->bool)
                         (i :num->num)) (x' :num->num))))))))
                 (((!) :((num->num)->bool)->bool)
                  (\(i :num->num).
                   (((!) :((num->num)->bool)->bool)
                    (\(x' :num->num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((FINITE :(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((i :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num))))))))
                          ((((/\) :bool->bool->bool)
                            (((!) :(num->bool)->bool)
                             (\(p :num).
                              ((((==>) :bool->bool->bool)
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((i :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               ((prime :num->bool) (p :num))))))
                           ((((=) :num->num->bool)
                             ((((*) :num->num->num)
                               ((((EXP) :num->num->num) (p :num))
                                ((i :num->num) (p :num))))
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((((DELETE) :(num->bool)->num->num->bool)
                                  ((GSPEC :(num->bool)->num->bool)
                                   (\(v :num).
                                    (((?) :(num->bool)->bool)
                                     (\(p :num).
                                      ((((SETSPEC :num->bool->num->bool)
                                         (v :num))
                                        (((~) :bool->bool)
                                         ((((=) :num->num->bool)
                                           ((i :num->num) (p :num)))
                                          ((NUMERAL :num->num)
                                           (_0 :num))))) (p :num)))))))
                                 (p :num)))
                               (\(p :num).
                                ((((EXP) :num->num->num) (p :num))
                                 ((i :num->num) (p :num)))))))
                            ((((*) :num->num->num) (p :num)) (m :num))))))
                        ((((/\) :bool->bool->bool)
                          ((FINITE :(num->bool)->bool)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((x' :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                (p :num))))))))
                         ((((/\) :bool->bool->bool)
                           (((!) :(num->bool)->bool)
                            (\(p :num).
                             ((((==>) :bool->bool->bool)
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((x' :num->num) (p :num)))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              ((prime :num->bool) (p :num))))))
                          ((((=) :num->num->bool)
                            ((((*) :num->num->num)
                              ((((EXP) :num->num->num) (p :num))
                               ((x' :num->num) (p :num))))
                             (((nproduct :(num->bool)->(num->num)->num)
                               ((((DELETE) :(num->bool)->num->num->bool)
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       (((~) :bool->bool)
                                        ((((=) :num->num->bool)
                                          ((x' :num->num) (p :num)))
                                         ((NUMERAL :num->num)
                                          (_0 :num))))) (p :num)))))))
                                (p :num)))
                              (\(p :num).
                               ((((EXP) :num->num->num) (p :num))
                                ((x' :num->num) (p :num)))))))
                           ((((*) :num->num->num) (p :num)) (m :num)))))))
                      ((((=) :(num->num)->(num->num)->bool)
                        (i :num->num)) (x' :num->num)))))))) [130]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),37,41,40,80;
                ((((==>) :bool->bool->bool)
                  (((!) :((num->num)->bool)->bool)
                   (\(i :num->num).
                    (((!) :((num->num)->bool)->bool)
                     (\(x' :num->num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((FINITE :(num->bool)->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((i :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p :num))))))))
                           ((((/\) :bool->bool->bool)
                             (((!) :(num->bool)->bool)
                              (\(p :num).
                               ((((==>) :bool->bool->bool)
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((i :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                ((prime :num->bool) (p :num))))))
                            ((((=) :num->num->bool)
                              ((((*) :num->num->num)
                                ((((COND :bool->num->num->num)
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((i :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  ((((EXP) :num->num->num) (p :num))
                                   ((i :num->num) (p :num))))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               (((nproduct :(num->bool)->(num->num)->num)
                                 ((((DELETE) :(num->bool)->num->num->bool)
                                   ((GSPEC :(num->bool)->num->bool)
                                    (\(v :num).
                                     (((?) :(num->bool)->bool)
                                      (\(p :num).
                                       ((((SETSPEC :num->bool->num->bool)
                                          (v :num))
                                         (((~) :bool->bool)
                                          ((((=) :num->num->bool)
                                            ((i :num->num) (p :num)))
                                           ((NUMERAL :num->num)
                                            (_0 :num))))) (p :num)))))))
                                  (p :num)))
                                (\(p :num).
                                 ((((EXP) :num->num->num) (p :num))
                                  ((i :num->num) (p :num)))))))
                             (m :num)))))
                         ((((/\) :bool->bool->bool)
                           ((FINITE :(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((x' :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num))))))))
                          ((((/\) :bool->bool->bool)
                            (((!) :(num->bool)->bool)
                             (\(p :num).
                              ((((==>) :bool->bool->bool)
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((x' :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               ((prime :num->bool) (p :num))))))
                           ((((=) :num->num->bool)
                             ((((*) :num->num->num)
                               ((((COND :bool->num->num->num)
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((x' :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 ((((EXP) :num->num->num) (p :num))
                                  ((x' :num->num) (p :num))))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((((DELETE) :(num->bool)->num->num->bool)
                                  ((GSPEC :(num->bool)->num->bool)
                                   (\(v :num).
                                    (((?) :(num->bool)->bool)
                                     (\(p :num).
                                      ((((SETSPEC :num->bool->num->bool)
                                         (v :num))
                                        (((~) :bool->bool)
                                         ((((=) :num->num->bool)
                                           ((x' :num->num) (p :num)))
                                          ((NUMERAL :num->num)
                                           (_0 :num))))) (p :num)))))))
                                 (p :num)))
                               (\(p :num).
                                ((((EXP) :num->num->num) (p :num))
                                 ((x' :num->num) (p :num)))))))
                            (m :num))))))
                       ((((=) :(num->num)->(num->num)->bool)
                         (i :num->num)) (x' :num->num))))))))
                 (((!) :((num->num)->bool)->bool)
                  (\(i :num->num).
                   (((!) :((num->num)->bool)->bool)
                    (\(x' :num->num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((FINITE :(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((i :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num))))))))
                          ((((/\) :bool->bool->bool)
                            (((!) :(num->bool)->bool)
                             (\(p :num).
                              ((((==>) :bool->bool->bool)
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((i :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               ((prime :num->bool) (p :num))))))
                           ((((=) :num->num->bool)
                             ((((*) :num->num->num)
                               ((((COND :bool->num->num->num)
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((i :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 ((((EXP) :num->num->num) (p :num))
                                  ((i :num->num) (p :num))))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((((DELETE) :(num->bool)->num->num->bool)
                                  ((GSPEC :(num->bool)->num->bool)
                                   (\(v :num).
                                    (((?) :(num->bool)->bool)
                                     (\(p :num).
                                      ((((SETSPEC :num->bool->num->bool)
                                         (v :num))
                                        (((~) :bool->bool)
                                         ((((=) :num->num->bool)
                                           ((i :num->num) (p :num)))
                                          ((NUMERAL :num->num)
                                           (_0 :num))))) (p :num)))))))
                                 (p :num)))
                               (\(p :num).
                                ((((EXP) :num->num->num) (p :num))
                                 ((i :num->num) (p :num)))))))
                            ((((*) :num->num->num) (p :num)) (m :num))))))
                        ((((/\) :bool->bool->bool)
                          ((FINITE :(num->bool)->bool)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((x' :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                (p :num))))))))
                         ((((/\) :bool->bool->bool)
                           (((!) :(num->bool)->bool)
                            (\(p :num).
                             ((((==>) :bool->bool->bool)
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((x' :num->num) (p :num)))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              ((prime :num->bool) (p :num))))))
                          ((((=) :num->num->bool)
                            ((((*) :num->num->num)
                              ((((COND :bool->num->num->num)
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((x' :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                ((((EXP) :num->num->num) (p :num))
                                 ((x' :num->num) (p :num))))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             (((nproduct :(num->bool)->(num->num)->num)
                               ((((DELETE) :(num->bool)->num->num->bool)
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       (((~) :bool->bool)
                                        ((((=) :num->num->bool)
                                          ((x' :num->num) (p :num)))
                                         ((NUMERAL :num->num)
                                          (_0 :num))))) (p :num)))))))
                                (p :num)))
                              (\(p :num).
                               ((((EXP) :num->num->num) (p :num))
                                ((x' :num->num) (p :num)))))))
                           ((((*) :num->num->num) (p :num)) (m :num)))))))
                      ((((=) :(num->num)->(num->num)->bool)
                        (i :num->num)) (x' :num->num)))))))) [131]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [MESON [EXP] (parse_term "(if ~(x = 0) then p EXP x else 1) = p EXP x")]),37,41,40,130;
                ((((==>) :bool->bool->bool)
                  (((!) :((num->num)->bool)->bool)
                   (\(i :num->num).
                    (((!) :((num->num)->bool)->bool)
                     (\(x' :num->num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((FINITE :(num->bool)->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((i :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p :num))))))))
                           ((((/\) :bool->bool->bool)
                             (((!) :(num->bool)->bool)
                              (\(p :num).
                               ((((==>) :bool->bool->bool)
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((i :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                ((prime :num->bool) (p :num))))))
                            ((((=) :num->num->bool)
                              ((((*) :num->num->num)
                                ((((COND :bool->num->num->num)
                                   ((((IN) :num->(num->bool)->bool)
                                     (p :num))
                                    ((GSPEC :(num->bool)->num->bool)
                                     (\(v :num).
                                      (((?) :(num->bool)->bool)
                                       (\(p :num).
                                        ((((SETSPEC :num->bool->num->bool)
                                           (v :num))
                                          (((~) :bool->bool)
                                           ((((=) :num->num->bool)
                                             ((i :num->num) (p :num)))
                                            ((NUMERAL :num->num)
                                             (_0 :num))))) (p :num))))))))
                                  ((((EXP) :num->num->num) (p :num))
                                   ((i :num->num) (p :num))))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               (((nproduct :(num->bool)->(num->num)->num)
                                 ((((DELETE) :(num->bool)->num->num->bool)
                                   ((GSPEC :(num->bool)->num->bool)
                                    (\(v :num).
                                     (((?) :(num->bool)->bool)
                                      (\(p :num).
                                       ((((SETSPEC :num->bool->num->bool)
                                          (v :num))
                                         (((~) :bool->bool)
                                          ((((=) :num->num->bool)
                                            ((i :num->num) (p :num)))
                                           ((NUMERAL :num->num)
                                            (_0 :num))))) (p :num)))))))
                                  (p :num)))
                                (\(p :num).
                                 ((((EXP) :num->num->num) (p :num))
                                  ((i :num->num) (p :num)))))))
                             (m :num)))))
                         ((((/\) :bool->bool->bool)
                           ((FINITE :(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((x' :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num))))))))
                          ((((/\) :bool->bool->bool)
                            (((!) :(num->bool)->bool)
                             (\(p :num).
                              ((((==>) :bool->bool->bool)
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((x' :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               ((prime :num->bool) (p :num))))))
                           ((((=) :num->num->bool)
                             ((((*) :num->num->num)
                               ((((COND :bool->num->num->num)
                                  ((((IN) :num->(num->bool)->bool)
                                    (p :num))
                                   ((GSPEC :(num->bool)->num->bool)
                                    (\(v :num).
                                     (((?) :(num->bool)->bool)
                                      (\(p :num).
                                       ((((SETSPEC :num->bool->num->bool)
                                          (v :num))
                                         (((~) :bool->bool)
                                          ((((=) :num->num->bool)
                                            ((x' :num->num) (p :num)))
                                           ((NUMERAL :num->num)
                                            (_0 :num))))) (p :num))))))))
                                 ((((EXP) :num->num->num) (p :num))
                                  ((x' :num->num) (p :num))))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((((DELETE) :(num->bool)->num->num->bool)
                                  ((GSPEC :(num->bool)->num->bool)
                                   (\(v :num).
                                    (((?) :(num->bool)->bool)
                                     (\(p :num).
                                      ((((SETSPEC :num->bool->num->bool)
                                         (v :num))
                                        (((~) :bool->bool)
                                         ((((=) :num->num->bool)
                                           ((x' :num->num) (p :num)))
                                          ((NUMERAL :num->num)
                                           (_0 :num))))) (p :num)))))))
                                 (p :num)))
                               (\(p :num).
                                ((((EXP) :num->num->num) (p :num))
                                 ((x' :num->num) (p :num)))))))
                            (m :num))))))
                       ((((=) :(num->num)->(num->num)->bool)
                         (i :num->num)) (x' :num->num))))))))
                 (((!) :((num->num)->bool)->bool)
                  (\(i :num->num).
                   (((!) :((num->num)->bool)->bool)
                    (\(x' :num->num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((FINITE :(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((i :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num))))))))
                          ((((/\) :bool->bool->bool)
                            (((!) :(num->bool)->bool)
                             (\(p :num).
                              ((((==>) :bool->bool->bool)
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((i :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               ((prime :num->bool) (p :num))))))
                           ((((=) :num->num->bool)
                             ((((*) :num->num->num)
                               ((((COND :bool->num->num->num)
                                  ((((IN) :num->(num->bool)->bool)
                                    (p :num))
                                   ((GSPEC :(num->bool)->num->bool)
                                    (\(v :num).
                                     (((?) :(num->bool)->bool)
                                      (\(p :num).
                                       ((((SETSPEC :num->bool->num->bool)
                                          (v :num))
                                         (((~) :bool->bool)
                                          ((((=) :num->num->bool)
                                            ((i :num->num) (p :num)))
                                           ((NUMERAL :num->num)
                                            (_0 :num))))) (p :num))))))))
                                 ((((EXP) :num->num->num) (p :num))
                                  ((i :num->num) (p :num))))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((((DELETE) :(num->bool)->num->num->bool)
                                  ((GSPEC :(num->bool)->num->bool)
                                   (\(v :num).
                                    (((?) :(num->bool)->bool)
                                     (\(p :num).
                                      ((((SETSPEC :num->bool->num->bool)
                                         (v :num))
                                        (((~) :bool->bool)
                                         ((((=) :num->num->bool)
                                           ((i :num->num) (p :num)))
                                          ((NUMERAL :num->num)
                                           (_0 :num))))) (p :num)))))))
                                 (p :num)))
                               (\(p :num).
                                ((((EXP) :num->num->num) (p :num))
                                 ((i :num->num) (p :num)))))))
                            ((((*) :num->num->num) (p :num)) (m :num))))))
                        ((((/\) :bool->bool->bool)
                          ((FINITE :(num->bool)->bool)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((x' :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                (p :num))))))))
                         ((((/\) :bool->bool->bool)
                           (((!) :(num->bool)->bool)
                            (\(p :num).
                             ((((==>) :bool->bool->bool)
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((x' :num->num) (p :num)))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              ((prime :num->bool) (p :num))))))
                          ((((=) :num->num->bool)
                            ((((*) :num->num->num)
                              ((((COND :bool->num->num->num)
                                 ((((IN) :num->(num->bool)->bool)
                                   (p :num))
                                  ((GSPEC :(num->bool)->num->bool)
                                   (\(v :num).
                                    (((?) :(num->bool)->bool)
                                     (\(p :num).
                                      ((((SETSPEC :num->bool->num->bool)
                                         (v :num))
                                        (((~) :bool->bool)
                                         ((((=) :num->num->bool)
                                           ((x' :num->num) (p :num)))
                                          ((NUMERAL :num->num)
                                           (_0 :num))))) (p :num))))))))
                                ((((EXP) :num->num->num) (p :num))
                                 ((x' :num->num) (p :num))))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num)))))
                             (((nproduct :(num->bool)->(num->num)->num)
                               ((((DELETE) :(num->bool)->num->num->bool)
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       (((~) :bool->bool)
                                        ((((=) :num->num->bool)
                                          ((x' :num->num) (p :num)))
                                         ((NUMERAL :num->num)
                                          (_0 :num))))) (p :num)))))))
                                (p :num)))
                              (\(p :num).
                               ((((EXP) :num->num->num) (p :num))
                                ((x' :num->num) (p :num)))))))
                           ((((*) :num->num->num) (p :num)) (m :num)))))))
                      ((((=) :(num->num)->(num->num)->bool)
                        (i :num->num)) (x' :num->num)))))))) [132]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),37,41,40,131;
                ((((==>) :bool->bool->bool)
                  (((!) :((num->num)->bool)->bool)
                   (\(i :num->num).
                    (((!) :((num->num)->bool)->bool)
                     (\(x' :num->num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((FINITE :(num->bool)->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((i :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p :num))))))))
                           ((((/\) :bool->bool->bool)
                             (((!) :(num->bool)->bool)
                              (\(p :num).
                               ((((==>) :bool->bool->bool)
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((i :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                ((prime :num->bool) (p :num))))))
                            ((((=) :num->num->bool)
                              ((((COND :bool->num->num->num)
                                 ((FINITE :(num->bool)->bool)
                                  ((GSPEC :(num->bool)->num->bool)
                                   (\(v :num).
                                    (((?) :(num->bool)->bool)
                                     (\(p :num).
                                      ((((SETSPEC :num->bool->num->bool)
                                         (v :num))
                                        (((~) :bool->bool)
                                         ((((=) :num->num->bool)
                                           ((i :num->num) (p :num)))
                                          ((NUMERAL :num->num)
                                           (_0 :num))))) (p :num))))))))
                                ((((*) :num->num->num)
                                  ((((COND :bool->num->num->num)
                                     ((((IN) :num->(num->bool)->bool)
                                       (p :num))
                                      ((GSPEC :(num->bool)->num->bool)
                                       (\(v :num).
                                        (((?) :(num->bool)->bool)
                                         (\(p :num).
                                          ((((SETSPEC :num->bool->num->bool)
                                             (v :num))
                                            (((~) :bool->bool)
                                             ((((=) :num->num->bool)
                                               ((i :num->num) (p :num)))
                                              ((NUMERAL :num->num)
                                               (_0 :num))))) (p :num))))))))
                                    ((\(p :num).
                                      ((((EXP) :num->num->num)
                                        (p :num))
                                       ((i :num->num) (p :num))))
                                     (p :num)))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))
                                 (((nproduct :(num->bool)->(num->num)->num)
                                   ((((DELETE) :(num->bool)->num->num->bool)
                                     ((GSPEC :(num->bool)->num->bool)
                                      (\(v :num).
                                       (((?) :(num->bool)->bool)
                                        (\(p :num).
                                         ((((SETSPEC :num->bool->num->bool)
                                            (v :num))
                                           (((~) :bool->bool)
                                            ((((=) :num->num->bool)
                                              ((i :num->num) (p :num)))
                                             ((NUMERAL :num->num)
                                              (_0 :num))))) (p :num)))))))
                                    (p :num)))
                                  (\(p :num).
                                   ((((EXP) :num->num->num) (p :num))
                                    ((i :num->num) (p :num)))))))
                               (((nproduct :(num->bool)->(num->num)->num)
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       (((~) :bool->bool)
                                        ((((=) :num->num->bool)
                                          ((i :num->num) (p :num)))
                                         ((NUMERAL :num->num)
                                          (_0 :num))))) (p :num)))))))
                                (\(p :num).
                                 ((((EXP) :num->num->num) (p :num))
                                  ((i :num->num) (p :num)))))))
                             (m :num)))))
                         ((((/\) :bool->bool->bool)
                           ((FINITE :(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((x' :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num))))))))
                          ((((/\) :bool->bool->bool)
                            (((!) :(num->bool)->bool)
                             (\(p :num).
                              ((((==>) :bool->bool->bool)
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((x' :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               ((prime :num->bool) (p :num))))))
                           ((((=) :num->num->bool)
                             ((((COND :bool->num->num->num)
                                ((FINITE :(num->bool)->bool)
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       (((~) :bool->bool)
                                        ((((=) :num->num->bool)
                                          ((x' :num->num) (p :num)))
                                         ((NUMERAL :num->num)
                                          (_0 :num))))) (p :num))))))))
                               ((((*) :num->num->num)
                                 ((((COND :bool->num->num->num)
                                    ((((IN) :num->(num->bool)->bool)
                                      (p :num))
                                     ((GSPEC :(num->bool)->num->bool)
                                      (\(v :num).
                                       (((?) :(num->bool)->bool)
                                        (\(p :num).
                                         ((((SETSPEC :num->bool->num->bool)
                                            (v :num))
                                           (((~) :bool->bool)
                                            ((((=) :num->num->bool)
                                              ((x' :num->num) (p :num)))
                                             ((NUMERAL :num->num)
                                              (_0 :num))))) (p :num))))))))
                                   ((\(p :num).
                                     ((((EXP) :num->num->num) (p :num))
                                      ((x' :num->num) (p :num))))
                                    (p :num)))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                (((nproduct :(num->bool)->(num->num)->num)
                                  ((((DELETE) :(num->bool)->num->num->bool)
                                    ((GSPEC :(num->bool)->num->bool)
                                     (\(v :num).
                                      (((?) :(num->bool)->bool)
                                       (\(p :num).
                                        ((((SETSPEC :num->bool->num->bool)
                                           (v :num))
                                          (((~) :bool->bool)
                                           ((((=) :num->num->bool)
                                             ((x' :num->num) (p :num)))
                                            ((NUMERAL :num->num)
                                             (_0 :num))))) (p :num)))))))
                                   (p :num)))
                                 (\(p :num).
                                  ((((EXP) :num->num->num) (p :num))
                                   ((x' :num->num) (p :num)))))))
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((x' :num->num) (p :num)))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     (p :num)))))))
                               (\(p :num).
                                ((((EXP) :num->num->num) (p :num))
                                 ((x' :num->num) (p :num)))))))
                            (m :num))))))
                       ((((=) :(num->num)->(num->num)->bool)
                         (i :num->num)) (x' :num->num))))))))
                 (((!) :((num->num)->bool)->bool)
                  (\(i :num->num).
                   (((!) :((num->num)->bool)->bool)
                    (\(x' :num->num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((FINITE :(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((i :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num))))))))
                          ((((/\) :bool->bool->bool)
                            (((!) :(num->bool)->bool)
                             (\(p :num).
                              ((((==>) :bool->bool->bool)
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((i :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               ((prime :num->bool) (p :num))))))
                           ((((=) :num->num->bool)
                             ((((COND :bool->num->num->num)
                                ((FINITE :(num->bool)->bool)
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       (((~) :bool->bool)
                                        ((((=) :num->num->bool)
                                          ((i :num->num) (p :num)))
                                         ((NUMERAL :num->num)
                                          (_0 :num))))) (p :num))))))))
                               ((((*) :num->num->num)
                                 ((((COND :bool->num->num->num)
                                    ((((IN) :num->(num->bool)->bool)
                                      (p :num))
                                     ((GSPEC :(num->bool)->num->bool)
                                      (\(v :num).
                                       (((?) :(num->bool)->bool)
                                        (\(p :num).
                                         ((((SETSPEC :num->bool->num->bool)
                                            (v :num))
                                           (((~) :bool->bool)
                                            ((((=) :num->num->bool)
                                              ((i :num->num) (p :num)))
                                             ((NUMERAL :num->num)
                                              (_0 :num))))) (p :num))))))))
                                   ((\(p :num).
                                     ((((EXP) :num->num->num) (p :num))
                                      ((i :num->num) (p :num))))
                                    (p :num)))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))
                                (((nproduct :(num->bool)->(num->num)->num)
                                  ((((DELETE) :(num->bool)->num->num->bool)
                                    ((GSPEC :(num->bool)->num->bool)
                                     (\(v :num).
                                      (((?) :(num->bool)->bool)
                                       (\(p :num).
                                        ((((SETSPEC :num->bool->num->bool)
                                           (v :num))
                                          (((~) :bool->bool)
                                           ((((=) :num->num->bool)
                                             ((i :num->num) (p :num)))
                                            ((NUMERAL :num->num)
                                             (_0 :num))))) (p :num)))))))
                                   (p :num)))
                                 (\(p :num).
                                  ((((EXP) :num->num->num) (p :num))
                                   ((i :num->num) (p :num)))))))
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((i :num->num) (p :num)))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     (p :num)))))))
                               (\(p :num).
                                ((((EXP) :num->num->num) (p :num))
                                 ((i :num->num) (p :num)))))))
                            ((((*) :num->num->num) (p :num)) (m :num))))))
                        ((((/\) :bool->bool->bool)
                          ((FINITE :(num->bool)->bool)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((x' :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                (p :num))))))))
                         ((((/\) :bool->bool->bool)
                           (((!) :(num->bool)->bool)
                            (\(p :num).
                             ((((==>) :bool->bool->bool)
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((x' :num->num) (p :num)))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              ((prime :num->bool) (p :num))))))
                          ((((=) :num->num->bool)
                            ((((COND :bool->num->num->num)
                               ((FINITE :(num->bool)->bool)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((x' :num->num) (p :num)))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     (p :num))))))))
                              ((((*) :num->num->num)
                                ((((COND :bool->num->num->num)
                                   ((((IN) :num->(num->bool)->bool)
                                     (p :num))
                                    ((GSPEC :(num->bool)->num->bool)
                                     (\(v :num).
                                      (((?) :(num->bool)->bool)
                                       (\(p :num).
                                        ((((SETSPEC :num->bool->num->bool)
                                           (v :num))
                                          (((~) :bool->bool)
                                           ((((=) :num->num->bool)
                                             ((x' :num->num) (p :num)))
                                            ((NUMERAL :num->num)
                                             (_0 :num))))) (p :num))))))))
                                  ((\(p :num).
                                    ((((EXP) :num->num->num) (p :num))
                                     ((x' :num->num) (p :num))))
                                   (p :num)))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))
                               (((nproduct :(num->bool)->(num->num)->num)
                                 ((((DELETE) :(num->bool)->num->num->bool)
                                   ((GSPEC :(num->bool)->num->bool)
                                    (\(v :num).
                                     (((?) :(num->bool)->bool)
                                      (\(p :num).
                                       ((((SETSPEC :num->bool->num->bool)
                                          (v :num))
                                         (((~) :bool->bool)
                                          ((((=) :num->num->bool)
                                            ((x' :num->num) (p :num)))
                                           ((NUMERAL :num->num)
                                            (_0 :num))))) (p :num)))))))
                                  (p :num)))
                                (\(p :num).
                                 ((((EXP) :num->num->num) (p :num))
                                  ((x' :num->num) (p :num)))))))
                             (((nproduct :(num->bool)->(num->num)->num)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((~) :bool->bool)
                                      ((((=) :num->num->bool)
                                        ((x' :num->num) (p :num)))
                                       ((NUMERAL :num->num) (_0 :num)))))
                                    (p :num)))))))
                              (\(p :num).
                               ((((EXP) :num->num->num) (p :num))
                                ((x' :num->num) (p :num)))))))
                           ((((*) :num->num->num) (p :num)) (m :num)))))))
                      ((((=) :(num->num)->(num->num)->bool)
                        (i :num->num)) (x' :num->num)))))))) [133]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [TAUT
     (parse_term
        "p /\\ q /\\ ((if p then x else y) = z) <=> p /\\ q /\\ x = z")])),37,41,40,132;
                ((((==>) :bool->bool->bool)
                  (((!) :((num->num)->bool)->bool)
                   (\(f :num->num).
                    (((!) :((num->bool)->bool)->bool)
                     (\(s :num->bool).
                      ((((=) :num->num->bool)
                        (((nproduct :(num->bool)->(num->num)->num)
                          (s :num->bool)) (f :num->num)))
                       ((((COND :bool->num->num->num)
                          ((FINITE :(num->bool)->bool) (s :num->bool)))
                         ((((*) :num->num->num)
                           ((((COND :bool->num->num->num)
                              ((((IN) :num->(num->bool)->bool)
                                (p :num)) (s :num->bool)))
                             ((f :num->num) (p :num)))
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))))
                          (((nproduct :(num->bool)->(num->num)->num)
                            ((((DELETE) :(num->bool)->num->num->bool)
                              (s :num->bool)) (p :num))) (f :num->num))))
                        (((nproduct :(num->bool)->(num->num)->num)
                          (s :num->bool)) (f :num->num)))))))))
                 ((((==>) :bool->bool->bool)
                   (((!) :((num->num)->bool)->bool)
                    (\(i :num->num).
                     (((!) :((num->num)->bool)->bool)
                      (\(x' :num->num).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             ((FINITE :(num->bool)->bool)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    (((~) :bool->bool)
                                     ((((=) :num->num->bool)
                                       ((i :num->num) (p :num)))
                                      ((NUMERAL :num->num) (_0 :num)))))
                                   (p :num))))))))
                            ((((/\) :bool->bool->bool)
                              (((!) :(num->bool)->bool)
                               (\(p :num).
                                ((((==>) :bool->bool->bool)
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((i :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 ((prime :num->bool) (p :num))))))
                             ((((=) :num->num->bool)
                               (((nproduct :(num->bool)->(num->num)->num)
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       (((~) :bool->bool)
                                        ((((=) :num->num->bool)
                                          ((i :num->num) (p :num)))
                                         ((NUMERAL :num->num)
                                          (_0 :num))))) (p :num)))))))
                                (\(p :num).
                                 ((((EXP) :num->num->num) (p :num))
                                  ((i :num->num) (p :num))))))
                              (m :num)))))
                          ((((/\) :bool->bool->bool)
                            ((FINITE :(num->bool)->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((x' :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p :num))))))))
                           ((((/\) :bool->bool->bool)
                             (((!) :(num->bool)->bool)
                              (\(p :num).
                               ((((==>) :bool->bool->bool)
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((x' :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                ((prime :num->bool) (p :num))))))
                            ((((=) :num->num->bool)
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((x' :num->num) (p :num)))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     (p :num)))))))
                               (\(p :num).
                                ((((EXP) :num->num->num) (p :num))
                                 ((x' :num->num) (p :num))))))
                             (m :num))))))
                        ((((=) :(num->num)->(num->num)->bool)
                          (i :num->num)) (x' :num->num))))))))
                  (((!) :((num->num)->bool)->bool)
                   (\(i :num->num).
                    (((!) :((num->num)->bool)->bool)
                     (\(x' :num->num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((FINITE :(num->bool)->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((i :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p :num))))))))
                           ((((/\) :bool->bool->bool)
                             (((!) :(num->bool)->bool)
                              (\(p :num).
                               ((((==>) :bool->bool->bool)
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((i :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                ((prime :num->bool) (p :num))))))
                            ((((=) :num->num->bool)
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((i :num->num) (p :num)))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     (p :num)))))))
                               (\(p :num).
                                ((((EXP) :num->num->num) (p :num))
                                 ((i :num->num) (p :num))))))
                             ((((*) :num->num->num) (p :num)) (m :num))))))
                         ((((/\) :bool->bool->bool)
                           ((FINITE :(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((x' :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num))))))))
                          ((((/\) :bool->bool->bool)
                            (((!) :(num->bool)->bool)
                             (\(p :num).
                              ((((==>) :bool->bool->bool)
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((x' :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               ((prime :num->bool) (p :num))))))
                           ((((=) :num->num->bool)
                             (((nproduct :(num->bool)->(num->num)->num)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((~) :bool->bool)
                                      ((((=) :num->num->bool)
                                        ((x' :num->num) (p :num)))
                                       ((NUMERAL :num->num) (_0 :num)))))
                                    (p :num)))))))
                              (\(p :num).
                               ((((EXP) :num->num->num) (p :num))
                                ((x' :num->num) (p :num))))))
                            ((((*) :num->num->num) (p :num)) (m :num)))))))
                       ((((=) :(num->num)->(num->num)->bool)
                         (i :num->num)) (x' :num->num))))))))) [134]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (fun th -> ONCE_REWRITE_TAC [th])),37,41,40,133;
                ((((==>) :bool->bool->bool)
                  (((!) :((num->num)->bool)->bool)
                   (\(i :num->num).
                    (((!) :((num->num)->bool)->bool)
                     (\(x' :num->num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((FINITE :(num->bool)->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((i :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p :num))))))))
                           ((((/\) :bool->bool->bool)
                             (((!) :(num->bool)->bool)
                              (\(p :num).
                               ((((==>) :bool->bool->bool)
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((i :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                ((prime :num->bool) (p :num))))))
                            ((((=) :num->num->bool)
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((i :num->num) (p :num)))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     (p :num)))))))
                               (\(p :num).
                                ((((EXP) :num->num->num) (p :num))
                                 ((i :num->num) (p :num)))))) (m :num)))))
                         ((((/\) :bool->bool->bool)
                           ((FINITE :(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((x' :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num))))))))
                          ((((/\) :bool->bool->bool)
                            (((!) :(num->bool)->bool)
                             (\(p :num).
                              ((((==>) :bool->bool->bool)
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((x' :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               ((prime :num->bool) (p :num))))))
                           ((((=) :num->num->bool)
                             (((nproduct :(num->bool)->(num->num)->num)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((~) :bool->bool)
                                      ((((=) :num->num->bool)
                                        ((x' :num->num) (p :num)))
                                       ((NUMERAL :num->num) (_0 :num)))))
                                    (p :num)))))))
                              (\(p :num).
                               ((((EXP) :num->num->num) (p :num))
                                ((x' :num->num) (p :num)))))) (m :num))))))
                       ((((=) :(num->num)->(num->num)->bool)
                         (i :num->num)) (x' :num->num))))))))
                 (((!) :((num->num)->bool)->bool)
                  (\(i :num->num).
                   (((!) :((num->num)->bool)->bool)
                    (\(x' :num->num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((FINITE :(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((i :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num))))))))
                          ((((/\) :bool->bool->bool)
                            (((!) :(num->bool)->bool)
                             (\(p :num).
                              ((((==>) :bool->bool->bool)
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((i :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               ((prime :num->bool) (p :num))))))
                           ((((=) :num->num->bool)
                             (((nproduct :(num->bool)->(num->num)->num)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((~) :bool->bool)
                                      ((((=) :num->num->bool)
                                        ((i :num->num) (p :num)))
                                       ((NUMERAL :num->num) (_0 :num)))))
                                    (p :num)))))))
                              (\(p :num).
                               ((((EXP) :num->num->num) (p :num))
                                ((i :num->num) (p :num))))))
                            ((((*) :num->num->num) (p :num)) (m :num))))))
                        ((((/\) :bool->bool->bool)
                          ((FINITE :(num->bool)->bool)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((x' :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                (p :num))))))))
                         ((((/\) :bool->bool->bool)
                           (((!) :(num->bool)->bool)
                            (\(p :num).
                             ((((==>) :bool->bool->bool)
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((x' :num->num) (p :num)))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              ((prime :num->bool) (p :num))))))
                          ((((=) :num->num->bool)
                            (((nproduct :(num->bool)->(num->num)->num)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    (((~) :bool->bool)
                                     ((((=) :num->num->bool)
                                       ((x' :num->num) (p :num)))
                                      ((NUMERAL :num->num) (_0 :num)))))
                                   (p :num)))))))
                             (\(p :num).
                              ((((EXP) :num->num->num) (p :num))
                               ((x' :num->num) (p :num))))))
                           ((((*) :num->num->num) (p :num)) (m :num)))))))
                      ((((=) :(num->num)->(num->num)->bool)
                        (i :num->num)) (x' :num->num)))))))) [135]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "p:num") NPRODUCT_SPLITOFF_HACK)),37,41,40,134;
                ((((/\) :bool->bool->bool)
                  ((((==>) :bool->bool->bool)
                    (((?) :((num->num)->bool)->bool)
                     (\(i :num->num).
                      ((((/\) :bool->bool->bool)
                        ((FINITE :(num->bool)->bool)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(p :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((i :num->num) (p :num)))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              (p :num))))))))
                       ((((/\) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(p :num).
                           ((((==>) :bool->bool->bool)
                             (((~) :bool->bool)
                              ((((=) :num->num->bool)
                                ((i :num->num) (p :num)))
                               ((NUMERAL :num->num) (_0 :num)))))
                            ((prime :num->bool) (p :num))))))
                        ((((=) :num->num->bool)
                          (((nproduct :(num->bool)->(num->num)->num)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((i :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num)))))))
                           (\(p :num).
                            ((((EXP) :num->num->num) (p :num))
                             ((i :num->num) (p :num)))))) (m :num)))))))
                   (((?) :((num->num)->bool)->bool)
                    (\(i :num->num).
                     ((((/\) :bool->bool->bool)
                       ((FINITE :(num->bool)->bool)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              (((~) :bool->bool)
                               ((((=) :num->num->bool)
                                 ((i :num->num) (p :num)))
                                ((NUMERAL :num->num) (_0 :num)))))
                             (p :num))))))))
                      ((((/\) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(p :num).
                          ((((==>) :bool->bool->bool)
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((i :num->num) (p :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           ((prime :num->bool) (p :num))))))
                       ((((=) :num->num->bool)
                         (((nproduct :(num->bool)->(num->num)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((i :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                (p :num)))))))
                          (\(p :num).
                           ((((EXP) :num->num->num) (p :num))
                            ((i :num->num) (p :num))))))
                        ((((*) :num->num->num) (p :num)) (m :num)))))))))
                 ((((==>) :bool->bool->bool)
                   (((!) :((num->num)->bool)->bool)
                    (\(i :num->num).
                     (((!) :((num->num)->bool)->bool)
                      (\(x' :num->num).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             ((FINITE :(num->bool)->bool)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    (((~) :bool->bool)
                                     ((((=) :num->num->bool)
                                       ((i :num->num) (p :num)))
                                      ((NUMERAL :num->num) (_0 :num)))))
                                   (p :num))))))))
                            ((((/\) :bool->bool->bool)
                              (((!) :(num->bool)->bool)
                               (\(p :num).
                                ((((==>) :bool->bool->bool)
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((i :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 ((prime :num->bool) (p :num))))))
                             ((((=) :num->num->bool)
                               (((nproduct :(num->bool)->(num->num)->num)
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       (((~) :bool->bool)
                                        ((((=) :num->num->bool)
                                          ((i :num->num) (p :num)))
                                         ((NUMERAL :num->num)
                                          (_0 :num))))) (p :num)))))))
                                (\(p :num).
                                 ((((EXP) :num->num->num) (p :num))
                                  ((i :num->num) (p :num))))))
                              (m :num)))))
                          ((((/\) :bool->bool->bool)
                            ((FINITE :(num->bool)->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((x' :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p :num))))))))
                           ((((/\) :bool->bool->bool)
                             (((!) :(num->bool)->bool)
                              (\(p :num).
                               ((((==>) :bool->bool->bool)
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((x' :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                ((prime :num->bool) (p :num))))))
                            ((((=) :num->num->bool)
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((x' :num->num) (p :num)))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     (p :num)))))))
                               (\(p :num).
                                ((((EXP) :num->num->num) (p :num))
                                 ((x' :num->num) (p :num))))))
                             (m :num))))))
                        ((((=) :(num->num)->(num->num)->bool)
                          (i :num->num)) (x' :num->num))))))))
                  (((!) :((num->num)->bool)->bool)
                   (\(i :num->num).
                    (((!) :((num->num)->bool)->bool)
                     (\(x' :num->num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((FINITE :(num->bool)->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((i :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p :num))))))))
                           ((((/\) :bool->bool->bool)
                             (((!) :(num->bool)->bool)
                              (\(p :num).
                               ((((==>) :bool->bool->bool)
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((i :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                ((prime :num->bool) (p :num))))))
                            ((((=) :num->num->bool)
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((i :num->num) (p :num)))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     (p :num)))))))
                               (\(p :num).
                                ((((EXP) :num->num->num) (p :num))
                                 ((i :num->num) (p :num))))))
                             ((((*) :num->num->num) (p :num)) (m :num))))))
                         ((((/\) :bool->bool->bool)
                           ((FINITE :(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((x' :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num))))))))
                          ((((/\) :bool->bool->bool)
                            (((!) :(num->bool)->bool)
                             (\(p :num).
                              ((((==>) :bool->bool->bool)
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((x' :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               ((prime :num->bool) (p :num))))))
                           ((((=) :num->num->bool)
                             (((nproduct :(num->bool)->(num->num)->num)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((~) :bool->bool)
                                      ((((=) :num->num->bool)
                                        ((x' :num->num) (p :num)))
                                       ((NUMERAL :num->num) (_0 :num)))))
                                    (p :num)))))))
                              (\(p :num).
                               ((((EXP) :num->num->num) (p :num))
                                ((x' :num->num) (p :num))))))
                            ((((*) :num->num->num) (p :num)) (m :num)))))))
                       ((((=) :(num->num)->(num->num)->bool)
                         (i :num->num)) (x' :num->num))))))))) [136]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),37,41,40,79,135;
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    (((?) :((num->num)->bool)->bool)
                     (\(i :num->num).
                      ((((/\) :bool->bool->bool)
                        ((FINITE :(num->bool)->bool)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(p :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((i :num->num) (p :num)))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              (p :num))))))))
                       ((((/\) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(p :num).
                           ((((==>) :bool->bool->bool)
                             (((~) :bool->bool)
                              ((((=) :num->num->bool)
                                ((i :num->num) (p :num)))
                               ((NUMERAL :num->num) (_0 :num)))))
                            ((prime :num->bool) (p :num))))))
                        ((((=) :num->num->bool)
                          (((nproduct :(num->bool)->(num->num)->num)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((i :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num)))))))
                           (\(p :num).
                            ((((EXP) :num->num->num) (p :num))
                             ((i :num->num) (p :num)))))) (m :num)))))))
                   (((!) :((num->num)->bool)->bool)
                    (\(i :num->num).
                     (((!) :((num->num)->bool)->bool)
                      (\(x' :num->num).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             ((FINITE :(num->bool)->bool)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    (((~) :bool->bool)
                                     ((((=) :num->num->bool)
                                       ((i :num->num) (p :num)))
                                      ((NUMERAL :num->num) (_0 :num)))))
                                   (p :num))))))))
                            ((((/\) :bool->bool->bool)
                              (((!) :(num->bool)->bool)
                               (\(p :num).
                                ((((==>) :bool->bool->bool)
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((i :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 ((prime :num->bool) (p :num))))))
                             ((((=) :num->num->bool)
                               (((nproduct :(num->bool)->(num->num)->num)
                                 ((GSPEC :(num->bool)->num->bool)
                                  (\(v :num).
                                   (((?) :(num->bool)->bool)
                                    (\(p :num).
                                     ((((SETSPEC :num->bool->num->bool)
                                        (v :num))
                                       (((~) :bool->bool)
                                        ((((=) :num->num->bool)
                                          ((i :num->num) (p :num)))
                                         ((NUMERAL :num->num)
                                          (_0 :num))))) (p :num)))))))
                                (\(p :num).
                                 ((((EXP) :num->num->num) (p :num))
                                  ((i :num->num) (p :num))))))
                              (m :num)))))
                          ((((/\) :bool->bool->bool)
                            ((FINITE :(num->bool)->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((x' :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p :num))))))))
                           ((((/\) :bool->bool->bool)
                             (((!) :(num->bool)->bool)
                              (\(p :num).
                               ((((==>) :bool->bool->bool)
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((x' :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                ((prime :num->bool) (p :num))))))
                            ((((=) :num->num->bool)
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((x' :num->num) (p :num)))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     (p :num)))))))
                               (\(p :num).
                                ((((EXP) :num->num->num) (p :num))
                                 ((x' :num->num) (p :num))))))
                             (m :num))))))
                        ((((=) :(num->num)->(num->num)->bool)
                          (i :num->num)) (x' :num->num)))))))))
                 ((((/\) :bool->bool->bool)
                   (((?) :((num->num)->bool)->bool)
                    (\(i :num->num).
                     ((((/\) :bool->bool->bool)
                       ((FINITE :(num->bool)->bool)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              (((~) :bool->bool)
                               ((((=) :num->num->bool)
                                 ((i :num->num) (p :num)))
                                ((NUMERAL :num->num) (_0 :num)))))
                             (p :num))))))))
                      ((((/\) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(p :num).
                          ((((==>) :bool->bool->bool)
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((i :num->num) (p :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           ((prime :num->bool) (p :num))))))
                       ((((=) :num->num->bool)
                         (((nproduct :(num->bool)->(num->num)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((i :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                (p :num)))))))
                          (\(p :num).
                           ((((EXP) :num->num->num) (p :num))
                            ((i :num->num) (p :num))))))
                        ((((*) :num->num->num) (p :num)) (m :num))))))))
                  (((!) :((num->num)->bool)->bool)
                   (\(i :num->num).
                    (((!) :((num->num)->bool)->bool)
                     (\(x' :num->num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((FINITE :(num->bool)->bool)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((i :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p :num))))))))
                           ((((/\) :bool->bool->bool)
                             (((!) :(num->bool)->bool)
                              (\(p :num).
                               ((((==>) :bool->bool->bool)
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((i :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                ((prime :num->bool) (p :num))))))
                            ((((=) :num->num->bool)
                              (((nproduct :(num->bool)->(num->num)->num)
                                ((GSPEC :(num->bool)->num->bool)
                                 (\(v :num).
                                  (((?) :(num->bool)->bool)
                                   (\(p :num).
                                    ((((SETSPEC :num->bool->num->bool)
                                       (v :num))
                                      (((~) :bool->bool)
                                       ((((=) :num->num->bool)
                                         ((i :num->num) (p :num)))
                                        ((NUMERAL :num->num) (_0 :num)))))
                                     (p :num)))))))
                               (\(p :num).
                                ((((EXP) :num->num->num) (p :num))
                                 ((i :num->num) (p :num))))))
                             ((((*) :num->num->num) (p :num)) (m :num))))))
                         ((((/\) :bool->bool->bool)
                           ((FINITE :(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((x' :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num))))))))
                          ((((/\) :bool->bool->bool)
                            (((!) :(num->bool)->bool)
                             (\(p :num).
                              ((((==>) :bool->bool->bool)
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((x' :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               ((prime :num->bool) (p :num))))))
                           ((((=) :num->num->bool)
                             (((nproduct :(num->bool)->(num->num)->num)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((~) :bool->bool)
                                      ((((=) :num->num->bool)
                                        ((x' :num->num) (p :num)))
                                       ((NUMERAL :num->num) (_0 :num)))))
                                    (p :num)))))))
                              (\(p :num).
                               ((((EXP) :num->num->num) (p :num))
                                ((x' :num->num) (p :num))))))
                            ((((*) :num->num->num) (p :num)) (m :num)))))))
                       ((((=) :(num->num)->(num->num)->bool)
                         (i :num->num)) (x' :num->num))))))))) [137]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_AND),37,41,40,136;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),37,41,40,137;
            qed
              by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)),38,37,39;
            ((((==>) :bool->bool->bool)
              ((((==>) :bool->bool->bool)
                (((~) :bool->bool)
                 ((((=) :num->num->bool) (m :num))
                  ((NUMERAL :num->num) (_0 :num)))))
               ((((/\) :bool->bool->bool)
                 (((?) :((num->num)->bool)->bool)
                  (\(i :num->num).
                   ((((/\) :bool->bool->bool)
                     ((FINITE :(num->bool)->bool)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(p :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((i :num->num) (p :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           (p :num))))))))
                    ((((/\) :bool->bool->bool)
                      (((!) :(num->bool)->bool)
                       (\(p :num).
                        ((((==>) :bool->bool->bool)
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((i :num->num) (p :num)))
                            ((NUMERAL :num->num) (_0 :num)))))
                         ((prime :num->bool) (p :num))))))
                     ((((=) :num->num->bool)
                       (((nproduct :(num->bool)->(num->num)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(p :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((i :num->num) (p :num)))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              (p :num)))))))
                        (\(p :num).
                         ((((EXP) :num->num->num) (p :num))
                          ((i :num->num) (p :num)))))) (m :num)))))))
                (((!) :((num->num)->bool)->bool)
                 (\(i :num->num).
                  (((!) :((num->num)->bool)->bool)
                   (\(x' :num->num).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((FINITE :(num->bool)->bool)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((i :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                (p :num))))))))
                         ((((/\) :bool->bool->bool)
                           (((!) :(num->bool)->bool)
                            (\(p :num).
                             ((((==>) :bool->bool->bool)
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((i :num->num) (p :num)))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              ((prime :num->bool) (p :num))))))
                          ((((=) :num->num->bool)
                            (((nproduct :(num->bool)->(num->num)->num)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    (((~) :bool->bool)
                                     ((((=) :num->num->bool)
                                       ((i :num->num) (p :num)))
                                      ((NUMERAL :num->num) (_0 :num)))))
                                   (p :num)))))))
                             (\(p :num).
                              ((((EXP) :num->num->num) (p :num))
                               ((i :num->num) (p :num)))))) (m :num)))))
                       ((((/\) :bool->bool->bool)
                         ((FINITE :(num->bool)->bool)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(p :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((x' :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               (p :num))))))))
                        ((((/\) :bool->bool->bool)
                          (((!) :(num->bool)->bool)
                           (\(p :num).
                            ((((==>) :bool->bool->bool)
                              (((~) :bool->bool)
                               ((((=) :num->num->bool)
                                 ((x' :num->num) (p :num)))
                                ((NUMERAL :num->num) (_0 :num)))))
                             ((prime :num->bool) (p :num))))))
                         ((((=) :num->num->bool)
                           (((nproduct :(num->bool)->(num->num)->num)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(p :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   (((~) :bool->bool)
                                    ((((=) :num->num->bool)
                                      ((x' :num->num) (p :num)))
                                     ((NUMERAL :num->num) (_0 :num)))))
                                  (p :num)))))))
                            (\(p :num).
                             ((((EXP) :num->num->num) (p :num))
                              ((x' :num->num) (p :num)))))) (m :num))))))
                     ((((=) :(num->num)->(num->num)->bool)
                       (i :num->num)) (x' :num->num))))))))))
             ((((/\) :bool->bool->bool)
               (((?) :((num->num)->bool)->bool)
                (\(i :num->num).
                 ((((/\) :bool->bool->bool)
                   ((FINITE :(num->bool)->bool)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(p :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((i :num->num) (p :num)))
                            ((NUMERAL :num->num) (_0 :num)))))
                         (p :num))))))))
                  ((((/\) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(p :num).
                      ((((==>) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((=) :num->num->bool)
                           ((i :num->num) (p :num)))
                          ((NUMERAL :num->num) (_0 :num)))))
                       ((prime :num->bool) (p :num))))))
                   ((((=) :num->num->bool)
                     (((nproduct :(num->bool)->(num->num)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(p :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             (((~) :bool->bool)
                              ((((=) :num->num->bool)
                                ((i :num->num) (p :num)))
                               ((NUMERAL :num->num) (_0 :num)))))
                            (p :num)))))))
                      (\(p :num).
                       ((((EXP) :num->num->num) (p :num))
                        ((i :num->num) (p :num))))))
                    ((((*) :num->num->num) (p :num)) (m :num))))))))
              (((!) :((num->num)->bool)->bool)
               (\(i :num->num).
                (((!) :((num->num)->bool)->bool)
                 (\(x' :num->num).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((FINITE :(num->bool)->bool)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(p :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((i :num->num) (p :num)))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              (p :num))))))))
                       ((((/\) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(p :num).
                           ((((==>) :bool->bool->bool)
                             (((~) :bool->bool)
                              ((((=) :num->num->bool)
                                ((i :num->num) (p :num)))
                               ((NUMERAL :num->num) (_0 :num)))))
                            ((prime :num->bool) (p :num))))))
                        ((((=) :num->num->bool)
                          (((nproduct :(num->bool)->(num->num)->num)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((i :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num)))))))
                           (\(p :num).
                            ((((EXP) :num->num->num) (p :num))
                             ((i :num->num) (p :num))))))
                         ((((*) :num->num->num) (p :num)) (m :num))))))
                     ((((/\) :bool->bool->bool)
                       ((FINITE :(num->bool)->bool)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              (((~) :bool->bool)
                               ((((=) :num->num->bool)
                                 ((x' :num->num) (p :num)))
                                ((NUMERAL :num->num) (_0 :num)))))
                             (p :num))))))))
                      ((((/\) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(p :num).
                          ((((==>) :bool->bool->bool)
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((x' :num->num) (p :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           ((prime :num->bool) (p :num))))))
                       ((((=) :num->num->bool)
                         (((nproduct :(num->bool)->(num->num)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((x' :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                (p :num)))))))
                          (\(p :num).
                           ((((EXP) :num->num->num) (p :num))
                            ((x' :num->num) (p :num))))))
                        ((((*) :num->num->num) (p :num)) (m :num)))))))
                   ((((=) :(num->num)->(num->num)->bool) (i :num->num))
                    (x' :num->num))))))))) [138]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [MULT_EQ_0; DE_MORGAN_THM])),33,32,36;
            ((((==>) :bool->bool->bool)
              ((((==>) :bool->bool->bool)
                ((((<) :num->num->bool) (m :num))
                 ((((*) :num->num->num) (p :num)) (m :num))))
               ((((==>) :bool->bool->bool)
                 (((~) :bool->bool)
                  ((((=) :num->num->bool) (m :num))
                   ((NUMERAL :num->num) (_0 :num)))))
                ((((/\) :bool->bool->bool)
                  (((?) :((num->num)->bool)->bool)
                   (\(i :num->num).
                    ((((/\) :bool->bool->bool)
                      ((FINITE :(num->bool)->bool)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(p :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             (((~) :bool->bool)
                              ((((=) :num->num->bool)
                                ((i :num->num) (p :num)))
                               ((NUMERAL :num->num) (_0 :num)))))
                            (p :num))))))))
                     ((((/\) :bool->bool->bool)
                       (((!) :(num->bool)->bool)
                        (\(p :num).
                         ((((==>) :bool->bool->bool)
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((i :num->num) (p :num)))
                             ((NUMERAL :num->num) (_0 :num)))))
                          ((prime :num->bool) (p :num))))))
                      ((((=) :num->num->bool)
                        (((nproduct :(num->bool)->(num->num)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(p :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((i :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               (p :num)))))))
                         (\(p :num).
                          ((((EXP) :num->num->num) (p :num))
                           ((i :num->num) (p :num)))))) (m :num)))))))
                 (((!) :((num->num)->bool)->bool)
                  (\(i :num->num).
                   (((!) :((num->num)->bool)->bool)
                    (\(x' :num->num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((FINITE :(num->bool)->bool)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((i :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num))))))))
                          ((((/\) :bool->bool->bool)
                            (((!) :(num->bool)->bool)
                             (\(p :num).
                              ((((==>) :bool->bool->bool)
                                (((~) :bool->bool)
                                 ((((=) :num->num->bool)
                                   ((i :num->num) (p :num)))
                                  ((NUMERAL :num->num) (_0 :num)))))
                               ((prime :num->bool) (p :num))))))
                           ((((=) :num->num->bool)
                             (((nproduct :(num->bool)->(num->num)->num)
                               ((GSPEC :(num->bool)->num->bool)
                                (\(v :num).
                                 (((?) :(num->bool)->bool)
                                  (\(p :num).
                                   ((((SETSPEC :num->bool->num->bool)
                                      (v :num))
                                     (((~) :bool->bool)
                                      ((((=) :num->num->bool)
                                        ((i :num->num) (p :num)))
                                       ((NUMERAL :num->num) (_0 :num)))))
                                    (p :num)))))))
                              (\(p :num).
                               ((((EXP) :num->num->num) (p :num))
                                ((i :num->num) (p :num)))))) (m :num)))))
                        ((((/\) :bool->bool->bool)
                          ((FINITE :(num->bool)->bool)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((x' :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                (p :num))))))))
                         ((((/\) :bool->bool->bool)
                           (((!) :(num->bool)->bool)
                            (\(p :num).
                             ((((==>) :bool->bool->bool)
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((x' :num->num) (p :num)))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              ((prime :num->bool) (p :num))))))
                          ((((=) :num->num->bool)
                            (((nproduct :(num->bool)->(num->num)->num)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(p :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    (((~) :bool->bool)
                                     ((((=) :num->num->bool)
                                       ((x' :num->num) (p :num)))
                                      ((NUMERAL :num->num) (_0 :num)))))
                                   (p :num)))))))
                             (\(p :num).
                              ((((EXP) :num->num->num) (p :num))
                               ((x' :num->num) (p :num)))))) (m :num))))))
                      ((((=) :(num->num)->(num->num)->bool)
                        (i :num->num)) (x' :num->num)))))))))))
             ((((/\) :bool->bool->bool)
               (((?) :((num->num)->bool)->bool)
                (\(i :num->num).
                 ((((/\) :bool->bool->bool)
                   ((FINITE :(num->bool)->bool)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(p :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((i :num->num) (p :num)))
                            ((NUMERAL :num->num) (_0 :num)))))
                         (p :num))))))))
                  ((((/\) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(p :num).
                      ((((==>) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((=) :num->num->bool)
                           ((i :num->num) (p :num)))
                          ((NUMERAL :num->num) (_0 :num)))))
                       ((prime :num->bool) (p :num))))))
                   ((((=) :num->num->bool)
                     (((nproduct :(num->bool)->(num->num)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(p :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             (((~) :bool->bool)
                              ((((=) :num->num->bool)
                                ((i :num->num) (p :num)))
                               ((NUMERAL :num->num) (_0 :num)))))
                            (p :num)))))))
                      (\(p :num).
                       ((((EXP) :num->num->num) (p :num))
                        ((i :num->num) (p :num))))))
                    ((((*) :num->num->num) (p :num)) (m :num))))))))
              (((!) :((num->num)->bool)->bool)
               (\(i :num->num).
                (((!) :((num->num)->bool)->bool)
                 (\(x' :num->num).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((FINITE :(num->bool)->bool)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(p :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((i :num->num) (p :num)))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              (p :num))))))))
                       ((((/\) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(p :num).
                           ((((==>) :bool->bool->bool)
                             (((~) :bool->bool)
                              ((((=) :num->num->bool)
                                ((i :num->num) (p :num)))
                               ((NUMERAL :num->num) (_0 :num)))))
                            ((prime :num->bool) (p :num))))))
                        ((((=) :num->num->bool)
                          (((nproduct :(num->bool)->(num->num)->num)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((i :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num)))))))
                           (\(p :num).
                            ((((EXP) :num->num->num) (p :num))
                             ((i :num->num) (p :num))))))
                         ((((*) :num->num->num) (p :num)) (m :num))))))
                     ((((/\) :bool->bool->bool)
                       ((FINITE :(num->bool)->bool)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              (((~) :bool->bool)
                               ((((=) :num->num->bool)
                                 ((x' :num->num) (p :num)))
                                ((NUMERAL :num->num) (_0 :num)))))
                             (p :num))))))))
                      ((((/\) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(p :num).
                          ((((==>) :bool->bool->bool)
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((x' :num->num) (p :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           ((prime :num->bool) (p :num))))))
                       ((((=) :num->num->bool)
                         (((nproduct :(num->bool)->(num->num)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((x' :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                (p :num)))))))
                          (\(p :num).
                           ((((EXP) :num->num->num) (p :num))
                            ((x' :num->num) (p :num))))))
                        ((((*) :num->num->num) (p :num)) (m :num)))))))
                   ((((=) :(num->num)->(num->num)->bool) (i :num->num))
                    (x' :num->num))))))))) [139]
              by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),33,32,35,138;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "m:num")))),34,33,32,139;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)),5,4,31;
        (((!) :(num->bool)->bool)
         (\(p :num).
          (((!) :(num->bool)->bool)
           (\(x :num).
            ((((==>) :bool->bool->bool)
              ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
               ((((=) :num->num->bool) (n :num))
                ((((*) :num->num->num) (p :num)) (x :num)))))
             ((((/\) :bool->bool->bool)
               (((?) :((num->num)->bool)->bool)
                (\(i :num->num).
                 ((((/\) :bool->bool->bool)
                   ((FINITE :(num->bool)->bool)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(p :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((i :num->num) (p :num)))
                            ((NUMERAL :num->num) (_0 :num)))))
                         (p :num))))))))
                  ((((/\) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(p :num).
                      ((((==>) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((=) :num->num->bool)
                           ((i :num->num) (p :num)))
                          ((NUMERAL :num->num) (_0 :num)))))
                       ((prime :num->bool) (p :num))))))
                   ((((=) :num->num->bool)
                     (((nproduct :(num->bool)->(num->num)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(p :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             (((~) :bool->bool)
                              ((((=) :num->num->bool)
                                ((i :num->num) (p :num)))
                               ((NUMERAL :num->num) (_0 :num)))))
                            (p :num)))))))
                      (\(p :num).
                       ((((EXP) :num->num->num) (p :num))
                        ((i :num->num) (p :num)))))) (n :num)))))))
              (((!) :((num->num)->bool)->bool)
               (\(i :num->num).
                (((!) :((num->num)->bool)->bool)
                 (\(x' :num->num).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((FINITE :(num->bool)->bool)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(p :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               (((~) :bool->bool)
                                ((((=) :num->num->bool)
                                  ((i :num->num) (p :num)))
                                 ((NUMERAL :num->num) (_0 :num)))))
                              (p :num))))))))
                       ((((/\) :bool->bool->bool)
                         (((!) :(num->bool)->bool)
                          (\(p :num).
                           ((((==>) :bool->bool->bool)
                             (((~) :bool->bool)
                              ((((=) :num->num->bool)
                                ((i :num->num) (p :num)))
                               ((NUMERAL :num->num) (_0 :num)))))
                            ((prime :num->bool) (p :num))))))
                        ((((=) :num->num->bool)
                          (((nproduct :(num->bool)->(num->num)->num)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(p :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  (((~) :bool->bool)
                                   ((((=) :num->num->bool)
                                     ((i :num->num) (p :num)))
                                    ((NUMERAL :num->num) (_0 :num)))))
                                 (p :num)))))))
                           (\(p :num).
                            ((((EXP) :num->num->num) (p :num))
                             ((i :num->num) (p :num)))))) (n :num)))))
                     ((((/\) :bool->bool->bool)
                       ((FINITE :(num->bool)->bool)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              (((~) :bool->bool)
                               ((((=) :num->num->bool)
                                 ((x' :num->num) (p :num)))
                                ((NUMERAL :num->num) (_0 :num)))))
                             (p :num))))))))
                      ((((/\) :bool->bool->bool)
                        (((!) :(num->bool)->bool)
                         (\(p :num).
                          ((((==>) :bool->bool->bool)
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((x' :num->num) (p :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           ((prime :num->bool) (p :num))))))
                       ((((=) :num->num->bool)
                         (((nproduct :(num->bool)->(num->num)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(p :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 (((~) :bool->bool)
                                  ((((=) :num->num->bool)
                                    ((x' :num->num) (p :num)))
                                   ((NUMERAL :num->num) (_0 :num)))))
                                (p :num)))))))
                          (\(p :num).
                           ((((EXP) :num->num->num) (p :num))
                            ((x' :num->num) (p :num)))))) (n :num))))))
                   ((((=) :(num->num)->(num->num)->bool) (i :num->num))
                    (x' :num->num))))))))))))) [140]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "p:num"; parse_term "m:num"]),5,4,30;
        ((((==>) :bool->bool->bool)
          (((?) :(num->bool)->bool)
           (\(p :num).
            ((((/\) :bool->bool->bool) ((prime :num->bool) (p :num)))
             (((num_divides :num->num->bool) (p :num)) (n :num))))))
         ((((/\) :bool->bool->bool)
           (((?) :((num->num)->bool)->bool)
            (\(i :num->num).
             ((((/\) :bool->bool->bool)
               ((FINITE :(num->bool)->bool)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      (((~) :bool->bool)
                       ((((=) :num->num->bool)
                         ((i :num->num) (p :num)))
                        ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
              ((((/\) :bool->bool->bool)
                (((!) :(num->bool)->bool)
                 (\(p :num).
                  ((((==>) :bool->bool->bool)
                    (((~) :bool->bool)
                     ((((=) :num->num->bool) ((i :num->num) (p :num)))
                      ((NUMERAL :num->num) (_0 :num)))))
                   ((prime :num->bool) (p :num))))))
               ((((=) :num->num->bool)
                 (((nproduct :(num->bool)->(num->num)->num)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(p :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         (((~) :bool->bool)
                          ((((=) :num->num->bool)
                            ((i :num->num) (p :num)))
                           ((NUMERAL :num->num) (_0 :num))))) (p :num)))))))
                  (\(p :num).
                   ((((EXP) :num->num->num) (p :num))
                    ((i :num->num) (p :num)))))) (n :num)))))))
          (((!) :((num->num)->bool)->bool)
           (\(i :num->num).
            (((!) :((num->num)->bool)->bool)
             (\(x' :num->num).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((FINITE :(num->bool)->bool)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(p :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           (((~) :bool->bool)
                            ((((=) :num->num->bool)
                              ((i :num->num) (p :num)))
                             ((NUMERAL :num->num) (_0 :num)))))
                          (p :num))))))))
                   ((((/\) :bool->bool->bool)
                     (((!) :(num->bool)->bool)
                      (\(p :num).
                       ((((==>) :bool->bool->bool)
                         (((~) :bool->bool)
                          ((((=) :num->num->bool)
                            ((i :num->num) (p :num)))
                           ((NUMERAL :num->num) (_0 :num)))))
                        ((prime :num->bool) (p :num))))))
                    ((((=) :num->num->bool)
                      (((nproduct :(num->bool)->(num->num)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(p :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              (((~) :bool->bool)
                               ((((=) :num->num->bool)
                                 ((i :num->num) (p :num)))
                                ((NUMERAL :num->num) (_0 :num)))))
                             (p :num)))))))
                       (\(p :num).
                        ((((EXP) :num->num->num) (p :num))
                         ((i :num->num) (p :num)))))) (n :num)))))
                 ((((/\) :bool->bool->bool)
                   ((FINITE :(num->bool)->bool)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(p :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((x' :num->num) (p :num)))
                            ((NUMERAL :num->num) (_0 :num)))))
                         (p :num))))))))
                  ((((/\) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(p :num).
                      ((((==>) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((=) :num->num->bool)
                           ((x' :num->num) (p :num)))
                          ((NUMERAL :num->num) (_0 :num)))))
                       ((prime :num->bool) (p :num))))))
                   ((((=) :num->num->bool)
                     (((nproduct :(num->bool)->(num->num)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(p :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             (((~) :bool->bool)
                              ((((=) :num->num->bool)
                                ((x' :num->num) (p :num)))
                               ((NUMERAL :num->num) (_0 :num)))))
                            (p :num)))))))
                      (\(p :num).
                       ((((EXP) :num->num->num) (p :num))
                        ((x' :num->num) (p :num)))))) (n :num))))))
               ((((=) :(num->num)->(num->num)->bool) (i :num->num))
                (x' :num->num))))))))) [141]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [divides; RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM]),5,4,140;
        ((((/\) :bool->bool->bool)
          (((?) :((num->num)->bool)->bool)
           (\(i :num->num).
            ((((/\) :bool->bool->bool)
              ((FINITE :(num->bool)->bool)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     (((~) :bool->bool)
                      ((((=) :num->num->bool) ((i :num->num) (p :num)))
                       ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
             ((((/\) :bool->bool->bool)
               (((!) :(num->bool)->bool)
                (\(p :num).
                 ((((==>) :bool->bool->bool)
                   (((~) :bool->bool)
                    ((((=) :num->num->bool) ((i :num->num) (p :num)))
                     ((NUMERAL :num->num) (_0 :num)))))
                  ((prime :num->bool) (p :num))))))
              ((((=) :num->num->bool)
                (((nproduct :(num->bool)->(num->num)->num)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(p :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        (((~) :bool->bool)
                         ((((=) :num->num->bool)
                           ((i :num->num) (p :num)))
                          ((NUMERAL :num->num) (_0 :num))))) (p :num)))))))
                 (\(p :num).
                  ((((EXP) :num->num->num) (p :num))
                   ((i :num->num) (p :num)))))) (n :num)))))))
         (((!) :((num->num)->bool)->bool)
          (\(i :num->num).
           (((!) :((num->num)->bool)->bool)
            (\(x' :num->num).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((FINITE :(num->bool)->bool)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(p :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((i :num->num) (p :num)))
                            ((NUMERAL :num->num) (_0 :num)))))
                         (p :num))))))))
                  ((((/\) :bool->bool->bool)
                    (((!) :(num->bool)->bool)
                     (\(p :num).
                      ((((==>) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((=) :num->num->bool)
                           ((i :num->num) (p :num)))
                          ((NUMERAL :num->num) (_0 :num)))))
                       ((prime :num->bool) (p :num))))))
                   ((((=) :num->num->bool)
                     (((nproduct :(num->bool)->(num->num)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(p :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             (((~) :bool->bool)
                              ((((=) :num->num->bool)
                                ((i :num->num) (p :num)))
                               ((NUMERAL :num->num) (_0 :num)))))
                            (p :num)))))))
                      (\(p :num).
                       ((((EXP) :num->num->num) (p :num))
                        ((i :num->num) (p :num)))))) (n :num)))))
                ((((/\) :bool->bool->bool)
                  ((FINITE :(num->bool)->bool)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(p :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         (((~) :bool->bool)
                          ((((=) :num->num->bool)
                            ((x' :num->num) (p :num)))
                           ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
                 ((((/\) :bool->bool->bool)
                   (((!) :(num->bool)->bool)
                    (\(p :num).
                     ((((==>) :bool->bool->bool)
                       (((~) :bool->bool)
                        ((((=) :num->num->bool)
                          ((x' :num->num) (p :num)))
                         ((NUMERAL :num->num) (_0 :num)))))
                      ((prime :num->bool) (p :num))))))
                  ((((=) :num->num->bool)
                    (((nproduct :(num->bool)->(num->num)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(p :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            (((~) :bool->bool)
                             ((((=) :num->num->bool)
                               ((x' :num->num) (p :num)))
                              ((NUMERAL :num->num) (_0 :num)))))
                           (p :num)))))))
                     (\(p :num).
                      ((((EXP) :num->num->num) (p :num))
                       ((x' :num->num) (p :num)))))) (n :num))))))
              ((((=) :(num->num)->(num->num)->bool) (i :num->num))
               (x' :num->num)))))))) [142]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP PRIME_FACTOR))),5,4,29,141;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ALL_TAC),5,4,29,142;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "n = 1")),5,4,6,28;
  qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT DISCH_TAC),3;
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       ((((=) :num->num->bool) (n :num))
        ((NUMERAL :num->num) (_0 :num)))))
     ((((/\) :bool->bool->bool)
       (((?) :((num->num)->bool)->bool)
        (\(i :num->num).
         ((((/\) :bool->bool->bool)
           ((FINITE :(num->bool)->bool)
            ((GSPEC :(num->bool)->num->bool)
             (\(v :num).
              (((?) :(num->bool)->bool)
               (\(p :num).
                ((((SETSPEC :num->bool->num->bool) (v :num))
                  (((~) :bool->bool)
                   ((((=) :num->num->bool) ((i :num->num) (p :num)))
                    ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
          ((((/\) :bool->bool->bool)
            (((!) :(num->bool)->bool)
             (\(p :num).
              ((((==>) :bool->bool->bool)
                (((~) :bool->bool)
                 ((((=) :num->num->bool) ((i :num->num) (p :num)))
                  ((NUMERAL :num->num) (_0 :num)))))
               ((prime :num->bool) (p :num))))))
           ((((=) :num->num->bool)
             (((nproduct :(num->bool)->(num->num)->num)
               ((GSPEC :(num->bool)->num->bool)
                (\(v :num).
                 (((?) :(num->bool)->bool)
                  (\(p :num).
                   ((((SETSPEC :num->bool->num->bool) (v :num))
                     (((~) :bool->bool)
                      ((((=) :num->num->bool) ((i :num->num) (p :num)))
                       ((NUMERAL :num->num) (_0 :num))))) (p :num)))))))
              (\(p :num).
               ((((EXP) :num->num->num) (p :num))
                ((i :num->num) (p :num)))))) (n :num)))))))
      (((!) :((num->num)->bool)->bool)
       (\(i :num->num).
        (((!) :((num->num)->bool)->bool)
         (\(x' :num->num).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((/\) :bool->bool->bool)
                ((FINITE :(num->bool)->bool)
                 ((GSPEC :(num->bool)->num->bool)
                  (\(v :num).
                   (((?) :(num->bool)->bool)
                    (\(p :num).
                     ((((SETSPEC :num->bool->num->bool) (v :num))
                       (((~) :bool->bool)
                        ((((=) :num->num->bool)
                          ((i :num->num) (p :num)))
                         ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
               ((((/\) :bool->bool->bool)
                 (((!) :(num->bool)->bool)
                  (\(p :num).
                   ((((==>) :bool->bool->bool)
                     (((~) :bool->bool)
                      ((((=) :num->num->bool) ((i :num->num) (p :num)))
                       ((NUMERAL :num->num) (_0 :num)))))
                    ((prime :num->bool) (p :num))))))
                ((((=) :num->num->bool)
                  (((nproduct :(num->bool)->(num->num)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(p :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             ((i :num->num) (p :num)))
                            ((NUMERAL :num->num) (_0 :num)))))
                         (p :num)))))))
                   (\(p :num).
                    ((((EXP) :num->num->num) (p :num))
                     ((i :num->num) (p :num)))))) (n :num)))))
             ((((/\) :bool->bool->bool)
               ((FINITE :(num->bool)->bool)
                ((GSPEC :(num->bool)->num->bool)
                 (\(v :num).
                  (((?) :(num->bool)->bool)
                   (\(p :num).
                    ((((SETSPEC :num->bool->num->bool) (v :num))
                      (((~) :bool->bool)
                       ((((=) :num->num->bool)
                         ((x' :num->num) (p :num)))
                        ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
              ((((/\) :bool->bool->bool)
                (((!) :(num->bool)->bool)
                 (\(p :num).
                  ((((==>) :bool->bool->bool)
                    (((~) :bool->bool)
                     ((((=) :num->num->bool) ((x' :num->num) (p :num)))
                      ((NUMERAL :num->num) (_0 :num)))))
                   ((prime :num->bool) (p :num))))))
               ((((=) :num->num->bool)
                 (((nproduct :(num->bool)->(num->num)->num)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(p :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         (((~) :bool->bool)
                          ((((=) :num->num->bool)
                            ((x' :num->num) (p :num)))
                           ((NUMERAL :num->num) (_0 :num))))) (p :num)))))))
                  (\(p :num).
                   ((((EXP) :num->num->num) (p :num))
                    ((x' :num->num) (p :num)))))) (n :num))))))
           ((((=) :(num->num)->(num->num)->bool) (i :num->num))
            (x' :num->num))))))))))) [143]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),2;
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((==>) :bool->bool->bool)
      (((~) :bool->bool)
       ((((=) :num->num->bool) (n :num))
        ((NUMERAL :num->num) (_0 :num)))))
     (((?!) :((num->num)->bool)->bool)
      (\(i :num->num).
       ((((/\) :bool->bool->bool)
         ((FINITE :(num->bool)->bool)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(p :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                (((~) :bool->bool)
                 ((((=) :num->num->bool) ((i :num->num) (p :num)))
                  ((NUMERAL :num->num) (_0 :num))))) (p :num))))))))
        ((((/\) :bool->bool->bool)
          (((!) :(num->bool)->bool)
           (\(p :num).
            ((((==>) :bool->bool->bool)
              (((~) :bool->bool)
               ((((=) :num->num->bool) ((i :num->num) (p :num)))
                ((NUMERAL :num->num) (_0 :num)))))
             ((prime :num->bool) (p :num))))))
         ((((=) :num->num->bool)
           (((nproduct :(num->bool)->(num->num)->num)
             ((GSPEC :(num->bool)->num->bool)
              (\(v :num).
               (((?) :(num->bool)->bool)
                (\(p :num).
                 ((((SETSPEC :num->bool->num->bool) (v :num))
                   (((~) :bool->bool)
                    ((((=) :num->num->bool) ((i :num->num) (p :num)))
                     ((NUMERAL :num->num) (_0 :num))))) (p :num)))))))
            (\(p :num).
             ((((EXP) :num->num->num) (p :num))
              ((i :num->num) (p :num)))))) (n :num))))))))) [144]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXISTS_UNIQUE_THM]),143;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC
  [ARITH_RULE (parse_term "n = nproduct s f <=> nproduct s f = n")]),144;
|miz}));;

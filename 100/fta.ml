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
  ("@binding:100/fta.ml:92:4:FTA:0", {miz|!n.
    ~(n = 0)
    ==> (?!i.
             FINITE {p | ~(i p = 0)} /\
             (!p. ~(i p = 0) ==> prime p) /\
             n = nproduct {p | ~(i p = 0)} (\p. p EXP i p)) [1]
proof
  !n.
      (!m.
           m < n
           ==> ~(m = 0)
           ==> (?i.
                    FINITE {p | ~(i p = 0)} /\
                    (!p. ~(i p = 0) ==> prime p) /\
                    nproduct {p | ~(i p = 0)} (\p. p EXP i p) = m) /\
               (!i x'.
                    (FINITE {p | ~(i p = 0)} /\
                     (!p. ~(i p = 0) ==> prime p) /\
                     nproduct {p | ~(i p = 0)} (\p. p EXP i p) = m) /\
                    FINITE {p | ~(x' p = 0)} /\
                    (!p. ~(x' p = 0) ==> prime p) /\
                    nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) = m
                    ==> i = x'))
      ==> ~(n = 0)
      ==> (?i.
               FINITE {p | ~(i p = 0)} /\
               (!p. ~(i p = 0) ==> prime p) /\
               nproduct {p | ~(i p = 0)} (\p. p EXP i p) = n) /\
          (!i x'.
               (FINITE {p | ~(i p = 0)} /\
                (!p. ~(i p = 0) ==> prime p) /\
                nproduct {p | ~(i p = 0)} (\p. p EXP i p) = n) /\
               FINITE {p | ~(x' p = 0)} /\
               (!p. ~(x' p = 0) ==> prime p) /\
               nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) = n
               ==> i = x') [2]
  proof
    let n be num;
    ~(n = 0)
    ==> (!m.
    m < n
    ==> ~(m = 0)
    ==> (?i.
            FINITE {p | ~(i p = 0)} /\
            (!p. ~(i p = 0) ==> prime p) /\
            nproduct {p | ~(i p = 0)} (\p. p EXP i p) = m) /\
       (!i x'.
            (FINITE {p | ~(i p = 0)} /\
             (!p. ~(i p = 0) ==> prime p) /\
             nproduct {p | ~(i p = 0)} (\p. p EXP i p) = m) /\
            FINITE {p | ~(x' p = 0)} /\
            (!p. ~(x' p = 0) ==> prime p) /\
            nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) = m
            ==> i = x'))
    ==> (?i.
    FINITE {p | ~(i p = 0)} /\
    (!p. ~(i p = 0) ==> prime p) /\
    nproduct {p | ~(i p = 0)} (\p. p EXP i p) = n) /\
    (!i x'.
    (FINITE {p | ~(i p = 0)} /\
    (!p. ~(i p = 0) ==> prime p) /\
    nproduct {p | ~(i p = 0)} (\p. p EXP i p) = n) /\
    FINITE {p | ~(x' p = 0)} /\
    (!p. ~(x' p = 0) ==> prime p) /\
    nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) = n
    ==> i = x') [3]
    proof
      assume ~(n = 0) [4];
      assume !m.
                 m < n
                 ==> ~(m = 0)
                 ==> (?i.
                          FINITE {p | ~(i p = 0)} /\
                          (!p. ~(i p = 0) ==> prime p) /\
                          nproduct {p | ~(i p = 0)} (\p. p EXP i p) = m) /\
                     (!i x'.
                          (FINITE {p | ~(i p = 0)} /\
                           (!p. ~(i p = 0) ==> prime p) /\
                           nproduct {p | ~(i p = 0)} (\p. p EXP i p) =
                           m) /\
                          FINITE {p | ~(x' p = 0)} /\
                          (!p. ~(x' p = 0) ==> prime p) /\
                          nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) =
                          m
                          ==> i = x') [5];
      n = 1
      ==> (?i.
               FINITE {p | ~(i p = 0)} /\
               (!p. ~(i p = 0) ==> prime p) /\
               nproduct {p | ~(i p = 0)} (\p. p EXP i p) = n) /\
          (!i x'.
               (FINITE {p | ~(i p = 0)} /\
                (!p. ~(i p = 0) ==> prime p) /\
                nproduct {p | ~(i p = 0)} (\p. p EXP i p) = n) /\
               FINITE {p | ~(x' p = 0)} /\
               (!p. ~(x' p = 0) ==> prime p) /\
               nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) = n
               ==> i = x') [6]
      proof
        assume n = 1 [7];
        (FINITE :(num->bool)->bool) {p | ~((\n. 0) p = 0)} /\
        (!p. ~((\n. 0) p = 0) ==> prime p) /\
        (!x. ~((\n. 0) x = 0) ==> x = 1) [8]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [SET_RULE (parse_term "{p | F} = {}"); FINITE_RULES])),5,4,7;
        ?i.
            FINITE {p | ~(i p = 0)} /\
            (!p. ~(i p = 0) ==> prime p) /\
            (!x. ~(i x = 0) ==> x = 1) [9]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "\\n:num. 0")),5,4,7,8;
        !i x'.
            FINITE {p | ~(i p = 0)} /\
            (!p. ~(i p = 0) ==> prime p) /\
            (!x. ~(i x = 0) ==> x = 1) /\
            FINITE {p | ~(x' p = 0)} /\
            (!p. ~(x' p = 0) ==> prime p) /\
            (!x. ~(x' x = 0) ==> x = 1)
            ==> (!x. i x = x' x) [10]
        proof
          let i x' be num->num;
          (!x. ~(x' x = 0) ==> x = 1)
          ==> (!p. ~(x' p = 0) ==> prime p)
          ==> FINITE {p | ~(x' p = 0)}
          ==> (!x. ~(i x = 0) ==> x = 1)
          ==> (!p. ~(i p = 0) ==> prime p)
          ==> FINITE {p | ~(i p = 0)}
          ==> (!x. i x = x' x) [11]
          proof
            assume !x. ~(x' x = 0) ==> x = 1 [12];
            assume !p. ~(x' p = 0) ==> prime p [13];
            assume FINITE {p | ~(x' p = 0)} [14];
            assume !x. ~(i x = 0) ==> x = 1 [15];
            assume !p. ~(i p = 0) ==> prime p [16];
            assume FINITE {p | ~(i p = 0)} [17];
            !q. i q = x' q [18]
            proof
              let q be num;
              q = 1 ==> i q = x' q [19]
              proof
                assume q = 1 [20];
                i 1 = x' 1 [21]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_1]),5,4,7,17,16,15,14,13,12,20;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,7,17,16,15,14,13,12,20,21;
              ~(q = 1) ==> i q = x' q [22]
              proof
                assume ~(q = 1) [23];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [PRIME_1]),5,4,7,17,16,15,14,13,12,23;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "q = 1")),5,4,7,17,16,15,14,13,12,19,22;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "q:num")),5,4,7,17,16,15,14,13,12,18;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),5,4,7,11;
        (?i.
             FINITE {p | ~(i p = 0)} /\
             (!p. ~(i p = 0) ==> prime p) /\
             (!x. ~(i x = 0) ==> x = 1)) /\
        (!i x'.
             FINITE {p | ~(i p = 0)} /\
             (!p. ~(i p = 0) ==> prime p) /\
             (!x. ~(i x = 0) ==> x = 1) /\
             FINITE {p | ~(x' p = 0)} /\
             (!p. ~(x' p = 0) ==> prime p) /\
             (!x. ~(x' x = 0) ==> x = 1)
             ==> (!x. i x = x' x)) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),5,4,7,9,10;
        ~((?i.
               ~(FINITE {p | ~(i p = 0)}
                 ==> (!p. ~(i p = 0) ==> prime p)
                 ==> ~(!x. ~(i x = 0) ==> x = 1)))
          ==> ~(!i x'.
                    ~(~(FINITE {p | ~(i p = 0)}
                        ==> (!p. ~(i p = 0) ==> prime p)
                        ==> ~(!x. ~(i x = 0) ==> x = 1))
                      ==> FINITE {p | ~(x' p = 0)}
                      ==> (!p. ~(x' p = 0) ==> prime p)
                      ==> ~(!x. ~(x' x = 0) ==> x = 1))
                    ==> i = x')) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; NOT_IMP; GSYM CONJ_ASSOC]),5,4,7,24;
        ~((?i.
               ~(FINITE {p | ~(i p = 0)}
                 ==> (!p. ~(i p = 0) ==> prime p)
                 ==> ~(nproduct {p | ~(i p = 0)} (\p. p EXP i p) = 1)))
          ==> ~(!i x'.
                    ~(~(FINITE {p | ~(i p = 0)}
                        ==> (!p. ~(i p = 0) ==> prime p)
                        ==> ~(nproduct {p | ~(i p = 0)} (\p. p EXP i p) =
                              1))
                      ==> FINITE {p | ~(x' p = 0)}
                      ==> (!p. ~(x' p = 0) ==> prime p)
                      ==> ~(nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) =
                            1))
                    ==> i = x')) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [NPRODUCT_EQ_1_EQ; EXP_EQ_1; IN_ELIM_THM]),5,4,7,25;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [TAUT (parse_term "a /\\ b <=> ~(a ==> ~b)")]),5,4,7,26;
      ~(n = 1)
      ==> (?i.
               FINITE {p | ~(i p = 0)} /\
               (!p. ~(i p = 0) ==> prime p) /\
               nproduct {p | ~(i p = 0)} (\p. p EXP i p) = n) /\
          (!i x'.
               (FINITE {p | ~(i p = 0)} /\
                (!p. ~(i p = 0) ==> prime p) /\
                nproduct {p | ~(i p = 0)} (\p. p EXP i p) = n) /\
               FINITE {p | ~(x' p = 0)} /\
               (!p. ~(x' p = 0) ==> prime p) /\
               nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) = n
               ==> i = x') [27]
      proof
        assume ~(n = 1) [28];
        !p m.
            prime p /\ n = p * m
            ==> (?i.
                     FINITE {p | ~(i p = 0)} /\
                     (!p. ~(i p = 0) ==> prime p) /\
                     nproduct {p | ~(i p = 0)} (\p. p EXP i p) = n) /\
                (!i x'.
                     (FINITE {p | ~(i p = 0)} /\
                      (!p. ~(i p = 0) ==> prime p) /\
                      nproduct {p | ~(i p = 0)} (\p. p EXP i p) = n) /\
                     FINITE {p | ~(x' p = 0)} /\
                     (!p. ~(x' p = 0) ==> prime p) /\
                     nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) = n
                     ==> i = x') [29]
        proof
          let p m be num;
          prime p
          ==> ~(p * m = 0)
          ==> (!m'.
                   m' < p * m
                   ==> ~(m' = 0)
                   ==> (?i.
                            FINITE {p | ~(i p = 0)} /\
                            (!p. ~(i p = 0) ==> prime p) /\
                            nproduct {p | ~(i p = 0)} (\p. p EXP i p) =
                            m') /\
                       (!i x'.
                            (FINITE {p | ~(i p = 0)} /\
                             (!p. ~(i p = 0) ==> prime p) /\
                             nproduct {p | ~(i p = 0)} (\p. p EXP i p) =
                             m') /\
                            FINITE {p | ~(x' p = 0)} /\
                            (!p. ~(x' p = 0) ==> prime p) /\
                            nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) =
                            m'
                            ==> i = x'))
          ==> (?i.
                   FINITE {p | ~(i p = 0)} /\
                   (!p. ~(i p = 0) ==> prime p) /\
                   nproduct {p | ~(i p = 0)} (\p. p EXP i p) = p * m) /\
              (!i x'.
                   (FINITE {p | ~(i p = 0)} /\
                    (!p. ~(i p = 0) ==> prime p) /\
                    nproduct {p | ~(i p = 0)} (\p. p EXP i p) = p * m) /\
                   FINITE {p | ~(x' p = 0)} /\
                   (!p. ~(x' p = 0) ==> prime p) /\
                   nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) = p * m
                   ==> i = x') [30]
          proof
            assume prime p [31];
            assume ~(p * m = 0) [32];
            assume !m'.
                       m' < p * m
                       ==> ~(m' = 0)
                       ==> (?i.
                                FINITE {p | ~(i p = 0)} /\
                                (!p. ~(i p = 0) ==> prime p) /\
                                nproduct {p | ~(i p = 0)}
                                (\p. p EXP i p) =
                                m') /\
                           (!i x'.
                                (FINITE {p | ~(i p = 0)} /\
                                 (!p. ~(i p = 0) ==> prime p) /\
                                 nproduct {p | ~(i p = 0)}
                                 (\p. p EXP i p) =
                                 m') /\
                                FINITE {p | ~(x' p = 0)} /\
                                (!p. ~(x' p = 0) ==> prime p) /\
                                nproduct {p | ~(x' p = 0)}
                                (\p. p EXP x' p) =
                                m'
                                ==> i = x') [33];
            m < p * m [34]
              by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [PRIME_FACTOR_LT]),32,31;
            prime p
            ==> ~(p = 0) /\ ~(m = 0)
            ==> (~(m = 0)
                 ==> (?i.
                          FINITE {p | ~(i p = 0)} /\
                          (!p. ~(i p = 0) ==> prime p) /\
                          nproduct {p | ~(i p = 0)} (\p. p EXP i p) = m) /\
                     (!i x'.
                          (FINITE {p | ~(i p = 0)} /\
                           (!p. ~(i p = 0) ==> prime p) /\
                           nproduct {p | ~(i p = 0)} (\p. p EXP i p) =
                           m) /\
                          FINITE {p | ~(x' p = 0)} /\
                          (!p. ~(x' p = 0) ==> prime p) /\
                          nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) =
                          m
                          ==> i = x'))
            ==> (?i.
                     FINITE {p | ~(i p = 0)} /\
                     (!p. ~(i p = 0) ==> prime p) /\
                     nproduct {p | ~(i p = 0)} (\p. p EXP i p) = p * m) /\
                (!i x'.
                     (FINITE {p | ~(i p = 0)} /\
                      (!p. ~(i p = 0) ==> prime p) /\
                      nproduct {p | ~(i p = 0)} (\p. p EXP i p) = p * m) /\
                     FINITE {p | ~(x' p = 0)} /\
                     (!p. ~(x' p = 0) ==> prime p) /\
                     nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) =
                     p * m
                     ==> i = x') [35]
            proof
              assume prime p [36];
              assume ~(p = 0) /\ ~(m = 0) [37];
              ~(m = 0)
              ==> ~(p = 0)
              ==> (~(m = 0)
                   ==> (?i.
                            FINITE {p | ~(i p = 0)} /\
                            (!p. ~(i p = 0) ==> prime p) /\
                            nproduct {p | ~(i p = 0)} (\p. p EXP i p) =
                            m) /\
                       (!i x'.
                            (FINITE {p | ~(i p = 0)} /\
                             (!p. ~(i p = 0) ==> prime p) /\
                             nproduct {p | ~(i p = 0)} (\p. p EXP i p) =
                             m) /\
                            FINITE {p | ~(x' p = 0)} /\
                            (!p. ~(x' p = 0) ==> prime p) /\
                            nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) =
                            m
                            ==> i = x'))
              ==> (?i.
                       FINITE {p | ~(i p = 0)} /\
                       (!p. ~(i p = 0) ==> prime p) /\
                       nproduct {p | ~(i p = 0)} (\p. p EXP i p) =
                       p * m) /\
                  (!i x'.
                       (FINITE {p | ~(i p = 0)} /\
                        (!p. ~(i p = 0) ==> prime p) /\
                        nproduct {p | ~(i p = 0)} (\p. p EXP i p) =
                        p * m) /\
                       FINITE {p | ~(x' p = 0)} /\
                       (!p. ~(x' p = 0) ==> prime p) /\
                       nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) =
                       p * m
                       ==> i = x') [38]
              proof
                assume ~(m = 0) [39];
                assume ~(p = 0) [40];
                !i.
                    nproduct {p | ~(i p = 0)} (\p. p EXP i p) = m
                    ==> (!p. ~(i p = 0) ==> prime p)
                    ==> FINITE {p | ~(i p = 0)}
                    ==> (?i.
                             FINITE {p | ~(i p = 0)} /\
                             (!p. ~(i p = 0) ==> prime p) /\
                             nproduct {p | ~(i p = 0)} (\p. p EXP i p) =
                             p * m) [41]
                proof
                  let i be num->num;
                  assume nproduct {p | ~(i p = 0)} (\p. p EXP i p) = m [42];
                  assume !p. ~(i p = 0) ==> prime p [43];
                  assume FINITE {p | ~(i p = 0)} [44];
                  !x.
                      ~((if x = p then i p + 1 else i x) = 0)
                      ==> x = p \/ ~(i x = 0) [45]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC []),36,40,39,44,43,42;
                  FINITE (p INSERT {p | ~(i p = 0)}) /\
                  {p' | ~((if p' = p then i p' + 1 else i p') = 0)} SUBSET
                  p INSERT {p | ~(i p = 0)} [46]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [SUBSET; FINITE_INSERT; IN_INSERT; IN_ELIM_THM]),36,40,39,44,43,42,45;
                  ?t.
                      FINITE t /\
                      {p' | ~((if p' = p then i p' + 1 else i p') = 0)} SUBSET
                      t [47]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "p INSERT {p:num | ~(i p = 0)}")),36,40,39,44,43,42,46;
                  FINITE
                  {p' | ~((if p' = p then i p' + 1 else i p') = 0)} [48]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),36,40,39,44,43,42,47;
                  FINITE
                  {p' | ~((if p' = p then i p' + 1 else i p') = 0)}
                  ==> (!p'.
                           ~((if p' = p then i p' + 1 else i p') = 0)
                           ==> prime p') /\
                      nproduct
                      {p' | ~((if p' = p then i p' + 1 else i p') = 0)}
                      (\p'. p' EXP (if p' = p then i p' + 1 else i p')) =
                      p * m [49]
                  proof
                    assume FINITE
                           {p' | ~((if p' = p then i p' + 1 else i p') =
                                   0)} [50];
                    !p'.
                        ~((if p' = p then i p' + 1 else i p') = 0)
                        ==> prime p' [51]
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ADD_EQ_0; ARITH_EQ]),36,40,39,44,43,42,50;
                    FINITE
                    {p' | ~((if p' = p then i p' + 1 else i p') = 0)}
                    ==> (!p. ~(i p = 0) ==> prime p)
                    ==> FINITE {p | ~(i p = 0)}
                    ==> ~(nproduct {p | ~(i p = 0)} (\p. p EXP i p) =
                          0)
                    ==> nproduct
                        {p' | ~((if p' = p then i p' + 1 else i p') =
                                0)}
                        (\p'.
                             p' EXP (if p' = p then i p' + 1 else i p')) =
                        p * nproduct {p | ~(i p = 0)} (\p. p EXP i p) [52]
                    proof
                      assume FINITE
                             {p' | ~((if p' = p then i p' + 1 else i p') =
                                     0)} [53];
                      assume !p. ~(i p = 0) ==> prime p [54];
                      assume FINITE {p | ~(i p = 0)} [55];
                      assume ~(nproduct {p | ~(i p = 0)}
                               (\p. p EXP i p) =
                               0) [56];
                      i p = 0
                      ==> p EXP (i p + 1) =
                          p * (if ~(i p = 0) then p EXP i p else 1) [57]
                      proof
                        assume i p = 0 [58];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [EXP_ADD; EXP_1; EXP; MULT_AC]),36,40,56,55,54,53,58;
                      ~(i p = 0)
                      ==> p EXP (i p + 1) =
                          p * (if ~(i p = 0) then p EXP i p else 1) [59]
                      proof
                        assume ~(i p = 0) [60];
                      qed
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [EXP_ADD; EXP_1; EXP; MULT_AC]),36,40,56,55,54,53,60;
                      p EXP (i p + 1) =
                      p * (if ~(i p = 0) then p EXP i p else 1) [61]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "(i:num->num) p = 0")),36,40,56,55,54,53,57,59;
                      FINITE
                      {p' | ~((if p' = p then i p + 1 else i p') = 0)}
                      ==> FINITE
                          ({p' | ~((if p' = p then i p' + 1 else i p') =
                                   0)} DELETE
                           p) /\
                          {p' | ~((if p' = p then i p' + 1 else i p') =
                                  0)} DELETE
                          p =
                          {p | ~(i p = 0)} DELETE p /\
                          (!x.
                               x IN
                               {p' | ~((if p' = p
                                        then i p' + 1
                                        else i p') =
                                       0)} DELETE
                               p
                               ==> (\p'.
                                        p' EXP
                                        (if p' = p
                                         then i p' + 1
                                         else i p'))
                                   x =
                                   (\p. p EXP i p) x) [62]
                      proof
                        assume FINITE
                               {p' | ~((if p' = p
                                        then i p + 1
                                        else i p') =
                                       0)} [63];
                        !x.
                            (~(if x = p then F else i x = 0) /\
                             ~(x = p)) =
                            (~(i x = 0) /\ ~(x = p)) [64]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (MESON_TAC []),36,40,56,55,54,63;
                        !x.
                            (~(if x = p then i p + 1 = 0 else i x = 0) /\
                             ~(x = p)) =
                            (~(i x = 0) /\ ~(x = p)) [65]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_EQ_0; ARITH]),36,40,56,55,54,63,64;
                        !x.
                            (~(if x = p
                               then (=) (i p + 1)
                               else (=) (i x))
                              0 /\
                             ~(x = p)) =
                            (~(i x = 0) /\ ~(x = p)) [66]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COND_RATOR]),36,40,56,55,54,63,65;
                        !x.
                            (~((if x = p then i p + 1 else i x) = 0) /\
                             ~(x = p)) =
                            (~(i x = 0) /\ ~(x = p)) [67]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COND_RAND]),36,40,56,55,54,63,66;
                      qed
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_DELETE; IN_DELETE; EXTENSION; IN_ELIM_THM])),36,40,56,55,54,63,67;
                      FINITE
                      ({p' | ~((if p' = p then i p' + 1 else i p') = 0)} DELETE
                       p) /\
                      {p' | ~((if p' = p then i p' + 1 else i p') = 0)} DELETE
                      p =
                      {p | ~(i p = 0)} DELETE p /\
                      (!x.
                           x IN
                           {p' | ~((if p' = p then i p' + 1 else i p') =
                                   0)} DELETE
                           p
                           ==> (\p'.
                                    p' EXP
                                    (if p' = p then i p' + 1 else i p'))
                               x =
                               (\p. p EXP i p) x) [68]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (SIMP_RULE []))),36,40,56,55,54,53,62;
                      nproduct
                      ({p' | ~((if p' = p then i p' + 1 else i p') = 0)} DELETE
                       p)
                      (\p'. p' EXP (if p' = p then i p' + 1 else i p')) =
                      nproduct ({p | ~(i p = 0)} DELETE p)
                      (\p. p EXP i p) [69]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NPRODUCT_EQ_GEN),36,40,56,55,54,53,68;
                      p EXP (i p + 1) *
                      nproduct
                      ({p' | ~((if p' = p then i p' + 1 else i p') = 0)} DELETE
                       p)
                      (\p'. p' EXP (if p' = p then i p' + 1 else i p')) =
                      (p * (if ~(i p = 0) then p EXP i p else 1)) *
                      nproduct ({p | ~(i p = 0)} DELETE p)
                      (\p. p EXP i p) [70]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (BINOP_TAC),36,40,56,55,54,53,61,69;
                      p EXP (i p + 1) *
                      nproduct
                      ({p' | ~((if p' = p then i p' + 1 else i p') = 0)} DELETE
                       p)
                      (\p'. p' EXP (if p' = p then i p' + 1 else i p')) =
                      p *
                      (if ~(i p = 0) then p EXP i p else 1) *
                      nproduct ({p | ~(i p = 0)} DELETE p)
                      (\p. p EXP i p) [71]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [MULT_ASSOC]),36,40,56,55,54,53,70;
                      (if FINITE
                          {p' | ~((if p' = p then i p' + 1 else i p') =
                                  0)}
                       then (if p IN
                                {p' | ~((if p' = p
                                         then i p' + 1
                                         else i p') =
                                        0)}
                             then (\p'.
                                       p' EXP
                                       (if p' = p
                                        then i p' + 1
                                        else i p'))
                                  p
                             else 1) *
                            nproduct
                            ({p' | ~((if p' = p then i p' + 1 else i p') =
                                     0)} DELETE
                             p)
                            (\p'.
                                 p' EXP
                                 (if p' = p then i p' + 1 else i p'))
                       else nproduct
                            {p' | ~((if p' = p then i p' + 1 else i p') =
                                    0)}
                            (\p'.
                                 p' EXP
                                 (if p' = p then i p' + 1 else i p'))) =
                      p *
                      (if FINITE {p | ~(i p = 0)}
                       then (if p IN {p | ~(i p = 0)}
                             then (\p. p EXP i p) p
                             else 1) *
                            nproduct ({p | ~(i p = 0)} DELETE p)
                            (\p. p EXP i p)
                       else nproduct {p | ~(i p = 0)} (\p. p EXP i p)) [72]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM; ADD_EQ_0; ARITH])),36,40,56,55,54,53,71;
                      (!f s.
                           nproduct s f =
                           (if FINITE s
                            then (if p IN s then f p else 1) *
                                 nproduct (s DELETE p) f
                            else nproduct s f))
                      ==> nproduct
                          {p' | ~((if p' = p then i p' + 1 else i p') =
                                  0)}
                          (\p'.
                               p' EXP
                               (if p' = p then i p' + 1 else i p')) =
                          p * nproduct {p | ~(i p = 0)} (\p. p EXP i p) [73]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (fun th -> ONCE_REWRITE_TAC [th])),36,40,56,55,54,53,72;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "p:num") NPRODUCT_SPLITOFF_HACK)),36,40,56,55,54,53,73;
                    nproduct
                    {p' | ~((if p' = p then i p' + 1 else i p') = 0)}
                    (\p'. p' EXP (if p' = p then i p' + 1 else i p')) =
                    p * m [74]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) SUBST_ALL_TAC SYM)),36,40,39,44,43,42,50,52;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),36,40,39,44,43,42,50,51,74;
                  FINITE
                  {p' | ~((if p' = p then i p' + 1 else i p') = 0)} /\
                  (FINITE
                   {p' | ~((if p' = p then i p' + 1 else i p') = 0)}
                   ==> (!p'.
                            ~((if p' = p then i p' + 1 else i p') = 0)
                            ==> prime p') /\
                       nproduct
                       {p' | ~((if p' = p then i p' + 1 else i p') = 0)}
                       (\p'.
                            p' EXP (if p' = p then i p' + 1 else i p')) =
                       p * m) [75]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),36,40,39,44,43,42,48,49;
                  FINITE
                  {p' | ~((if p' = p then i p' + 1 else i p') = 0)} /\
                  (!p'.
                       ~((if p' = p then i p' + 1 else i p') = 0)
                       ==> prime p') /\
                  nproduct
                  {p' | ~((if p' = p then i p' + 1 else i p') = 0)}
                  (\p'. p' EXP (if p' = p then i p' + 1 else i p')) =
                  p * m [76]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "a /\\ (a ==> b) ==> a /\\ b"))),36,40,39,44,43,42,75;
                  FINITE
                  {p' | ~((\q. if q = p then i q + 1 else i q) p' = 0)} /\
                  (!p'.
                       ~((\q. if q = p then i q + 1 else i q) p' = 0)
                       ==> prime p') /\
                  nproduct
                  {p' | ~((\q. if q = p then i q + 1 else i q) p' = 0)}
                  (\p'. p' EXP (\q. if q = p then i q + 1 else i q) p') =
                  p * m [77]
                    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),36,40,39,44,43,42,76;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\q:num. if q = p then i(q) + 1 else i(q)")),36,40,39,44,43,42,77;
                (?i.
                     FINITE {p | ~(i p = 0)} /\
                     (!p. ~(i p = 0) ==> prime p) /\
                     nproduct {p | ~(i p = 0)} (\p. p EXP i p) = m)
                ==> (?i.
                         FINITE {p | ~(i p = 0)} /\
                         (!p. ~(i p = 0) ==> prime p) /\
                         nproduct {p | ~(i p = 0)} (\p. p EXP i p) =
                         p * m) [78]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "i:num->num") STRIP_ASSUME_TAC)),36,40,39,41;
                (!i x'.
                     (FINITE {p | ~(i p = 0)} /\
                      (!p. ~(i p = 0) ==> prime p) /\
                      p EXP i p *
                      nproduct ({p | ~(i p = 0)} DELETE p)
                      (\p. p EXP i p) =
                      m) /\
                     FINITE {p | ~(x' p = 0)} /\
                     (!p. ~(x' p = 0) ==> prime p) /\
                     p EXP x' p *
                     nproduct ({p | ~(x' p = 0)} DELETE p)
                     (\p. p EXP x' p) =
                     m
                     ==> (!x. i x = x' x))
                ==> (!i x'.
                         (FINITE {p | ~(i p = 0)} /\
                          (!p. ~(i p = 0) ==> prime p) /\
                          p EXP i p *
                          nproduct ({p | ~(i p = 0)} DELETE p)
                          (\p. p EXP i p) =
                          p * m) /\
                         FINITE {p | ~(x' p = 0)} /\
                         (!p. ~(x' p = 0) ==> prime p) /\
                         p EXP x' p *
                         nproduct ({p | ~(x' p = 0)} DELETE p)
                         (\p. p EXP x' p) =
                         p * m
                         ==> (!x. i x = x' x)) [79]
                proof
                  assume !i x'.
                             (FINITE {p | ~(i p = 0)} /\
                              (!p. ~(i p = 0) ==> prime p) /\
                              p EXP i p *
                              nproduct ({p | ~(i p = 0)} DELETE p)
                              (\p. p EXP i p) =
                              m) /\
                             FINITE {p | ~(x' p = 0)} /\
                             (!p. ~(x' p = 0) ==> prime p) /\
                             p EXP x' p *
                             nproduct ({p | ~(x' p = 0)} DELETE p)
                             (\p. p EXP x' p) =
                             m
                             ==> (!x. i x = x' x) [80];
                  !j k.
                      (FINITE {p | ~(j p = 0)} /\
                       (!p. ~(j p = 0) ==> prime p) /\
                       p EXP j p *
                       nproduct ({p | ~(j p = 0)} DELETE p)
                       (\p. p EXP j p) =
                       p * m) /\
                      FINITE {p | ~(k p = 0)} /\
                      (!p. ~(k p = 0) ==> prime p) /\
                      p EXP k p *
                      nproduct ({p | ~(k p = 0)} DELETE p)
                      (\p. p EXP k p) =
                      p * m
                      ==> (!x. j x = k x) [81]
                  proof
                    let j k be num->num;
                    p EXP k p *
                    nproduct ({p | ~(k p = 0)} DELETE p)
                    (\p. p EXP k p) =
                    p * m
                    ==> (!p. ~(k p = 0) ==> prime p)
                    ==> FINITE {p | ~(k p = 0)}
                    ==> p EXP j p *
                        nproduct ({p | ~(j p = 0)} DELETE p)
                        (\p. p EXP j p) =
                        p * m
                    ==> (!p. ~(j p = 0) ==> prime p)
                    ==> FINITE {p | ~(j p = 0)}
                    ==> (!x. j x = k x) [82]
                    proof
                      assume p EXP k p *
                             nproduct ({p | ~(k p = 0)} DELETE p)
                             (\p. p EXP k p) =
                             p * m [83];
                      assume !p. ~(k p = 0) ==> prime p [84];
                      assume FINITE {p | ~(k p = 0)} [85];
                      assume p EXP j p *
                             nproduct ({p | ~(j p = 0)} DELETE p)
                             (\p. p EXP j p) =
                             p * m [86];
                      assume !p. ~(j p = 0) ==> prime p [87];
                      assume FINITE {p | ~(j p = 0)} [88];
                      p EXP (j p - 1) *
                      nproduct ({p | ~(j p = 0)} DELETE p)
                      (\p. p EXP j p) =
                      m
                      ==> ~(j p = 0)
                      ==> ~(k p = 0) /\
                          p EXP (k p - 1) *
                          nproduct ({p | ~(k p = 0)} DELETE p)
                          (\p. p EXP k p) =
                          m
                      ==> ((FINITE
                            {p' | ~((if p' = p then j p' - 1 else j p') =
                                    0)} /\
                            (!p'.
                                 ~((if p' = p then j p' - 1 else j p') =
                                   0)
                                 ==> prime p') /\
                            p EXP (j p - 1) *
                            nproduct
                            ({p' | ~((if p' = p then j p' - 1 else j p') =
                                     0)} DELETE
                             p)
                            (\p'.
                                 p' EXP
                                 (if p' = p then j p' - 1 else j p')) =
                            m) /\
                           FINITE
                           {p' | ~((if p' = p then k p' - 1 else k p') =
                                   0)} /\
                           (!p'.
                                ~((if p' = p then k p' - 1 else k p') =
                                  0)
                                ==> prime p') /\
                           p EXP (k p - 1) *
                           nproduct
                           ({p' | ~((if p' = p then k p' - 1 else k p') =
                                    0)} DELETE
                            p)
                           (\p'.
                                p' EXP
                                (if p' = p then k p' - 1 else k p')) =
                           m
                           ==> (!x.
                                    (if x = p then j x - 1 else j x) =
                                    (if x = p then k x - 1 else k x)))
                      ==> (!x. j x = k x) [89]
                      proof
                        assume p EXP (j p - 1) *
                               nproduct ({p | ~(j p = 0)} DELETE p)
                               (\p. p EXP j p) =
                               m [90];
                        assume ~(j p = 0) [91];
                        p EXP (k p - 1) *
                        nproduct ({p | ~(k p = 0)} DELETE p)
                        (\p. p EXP k p) =
                        m
                        ==> ~(k p = 0)
                        ==> ((FINITE
                              {p' | ~((if p' = p
                                       then j p' - 1
                                       else j p') =
                                      0)} /\
                              (!p'.
                                   ~((if p' = p then j p' - 1 else j p') =
                                     0)
                                   ==> prime p') /\
                              p EXP (j p - 1) *
                              nproduct
                              ({p' | ~((if p' = p
                                        then j p' - 1
                                        else j p') =
                                       0)} DELETE
                               p)
                              (\p'.
                                   p' EXP
                                   (if p' = p then j p' - 1 else j p')) =
                              m) /\
                             FINITE
                             {p' | ~((if p' = p then k p' - 1 else k p') =
                                     0)} /\
                             (!p'.
                                  ~((if p' = p then k p' - 1 else k p') =
                                    0)
                                  ==> prime p') /\
                             p EXP (k p - 1) *
                             nproduct
                             ({p' | ~((if p' = p
                                       then k p' - 1
                                       else k p') =
                                      0)} DELETE
                              p)
                             (\p'.
                                  p' EXP
                                  (if p' = p then k p' - 1 else k p')) =
                             m
                             ==> (!x.
                                      (if x = p then j x - 1 else j x) =
                                      (if x = p then k x - 1 else k x)))
                        ==> (!x. j x = k x) [92]
                        proof
                          assume p EXP (k p - 1) *
                                 nproduct ({p | ~(k p = 0)} DELETE p)
                                 (\p. p EXP k p) =
                                 m [93];
                          assume ~(k p = 0) [94];
                          !x.
                              ~(if x = p then j x - 1 = 0 else j x = 0)
                              ==> ~(j x = 0) [95]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),36,40,39,88,87,85,84,91,90,94,93;
                          FINITE {p | ~(j p = 0)} /\
                          {p' | ~(if p' = p
                                  then j p' - 1 = 0
                                  else j p' = 0)} SUBSET
                          {p | ~(j p = 0)} [96]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUBSET; IN_ELIM_THM]),36,40,39,88,87,85,84,91,90,94,93,95;
                          ?t.
                              FINITE t /\
                              {p' | ~(if p' = p
                                      then j p' - 1 = 0
                                      else j p' = 0)} SUBSET
                              t [97]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{p:num | ~(j p = 0)}")),36,40,39,88,87,85,84,91,90,94,93,96;
                          FINITE
                          {p' | ~(if p' = p
                                  then j p' - 1 = 0
                                  else j p' = 0)} [98]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),36,40,39,88,87,85,84,91,90,94,93,97;
                          !p'.
                              ~(if p' = p
                                then j p' - 1 = 0
                                else j p' = 0)
                              ==> prime p' [99]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUB_0]),36,40,39,88,87,85,84,91,90,94,93;
                          !x.
                              x IN {p' | ~(j p' = 0)} DELETE p
                              ==> (if x = p
                                   then x EXP (j x - 1)
                                   else x EXP j x) =
                                  x EXP j x [100]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [IN_DELETE; IN_ELIM_THM]),36,40,39,88,87,85,84,91,94,93;
                          FINITE ({p' | ~(j p' = 0)} DELETE p) /\
                          {p' | ~(j p' = 0)} DELETE p =
                          {p | ~(j p = 0)} DELETE p /\
                          (!x.
                               x IN {p' | ~(j p' = 0)} DELETE p
                               ==> (\p'.
                                        if p' = p
                                        then p' EXP (j p' - 1)
                                        else p' EXP j p')
                                   x =
                                   (\p. p EXP j p) x) [101]
                            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FINITE_DELETE])),36,40,39,88,87,85,84,91,94,93,100;
                          nproduct ({p' | ~(j p' = 0)} DELETE p)
                          (\p'.
                               if p' = p
                               then p' EXP (j p' - 1)
                               else p' EXP j p') =
                          nproduct ({p | ~(j p = 0)} DELETE p)
                          (\p. p EXP j p) [102]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NPRODUCT_EQ_GEN),36,40,39,88,87,85,84,91,94,93,101;
                          p EXP (j p - 1) *
                          nproduct ({p' | ~(j p' = 0)} DELETE p)
                          (\p'.
                               if p' = p
                               then p' EXP (j p' - 1)
                               else p' EXP j p') =
                          m [103]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> then_ (SUBST1_TAC (SYM th)) AP_TERM_TAC)),36,40,39,88,87,85,84,91,90,94,93,102;
                          !x.
                              ~(if x = p then k x - 1 = 0 else k x = 0)
                              ==> ~(k x = 0) [104]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),36,40,39,88,87,85,84,91,90,94,93;
                          FINITE {p | ~(k p = 0)} /\
                          {p' | ~(if p' = p
                                  then k p' - 1 = 0
                                  else k p' = 0)} SUBSET
                          {p | ~(k p = 0)} [105]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [SUBSET; IN_ELIM_THM]),36,40,39,88,87,85,84,91,90,94,93,104;
                          ?t.
                              FINITE t /\
                              {p' | ~(if p' = p
                                      then k p' - 1 = 0
                                      else k p' = 0)} SUBSET
                              t [106]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{p:num | ~(k p = 0)}")),36,40,39,88,87,85,84,91,90,94,93,105;
                          FINITE
                          {p' | ~(if p' = p
                                  then k p' - 1 = 0
                                  else k p' = 0)} [107]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FINITE_SUBSET),36,40,39,88,87,85,84,91,90,94,93,106;
                          !p'.
                              ~(if p' = p
                                then k p' - 1 = 0
                                else k p' = 0)
                              ==> prime p' [108]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [SUB_0]),36,40,39,88,87,85,84,91,90,94,93;
                          !x.
                              x IN {p' | ~(k p' = 0)} DELETE p
                              ==> (if x = p
                                   then x EXP (k x - 1)
                                   else x EXP k x) =
                                  x EXP k x [109]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (SIMP_TAC [IN_DELETE; IN_ELIM_THM]),36,40,39,88,87,85,84,91,90,94;
                          FINITE ({p' | ~(k p' = 0)} DELETE p) /\
                          {p' | ~(k p' = 0)} DELETE p =
                          {p | ~(k p = 0)} DELETE p /\
                          (!x.
                               x IN {p' | ~(k p' = 0)} DELETE p
                               ==> (\p'.
                                        if p' = p
                                        then p' EXP (k p' - 1)
                                        else p' EXP k p')
                                   x =
                                   (\p. p EXP k p) x) [110]
                            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [FINITE_DELETE])),36,40,39,88,87,85,84,91,90,94,109;
                          nproduct ({p' | ~(k p' = 0)} DELETE p)
                          (\p'.
                               if p' = p
                               then p' EXP (k p' - 1)
                               else p' EXP k p') =
                          nproduct ({p | ~(k p = 0)} DELETE p)
                          (\p. p EXP k p) [111]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC NPRODUCT_EQ_GEN),36,40,39,88,87,85,84,91,90,94,110;
                          p EXP (k p - 1) *
                          nproduct ({p' | ~(k p' = 0)} DELETE p)
                          (\p'.
                               if p' = p
                               then p' EXP (k p' - 1)
                               else p' EXP k p') =
                          m [112]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM (fun th -> then_ (SUBST1_TAC (SYM th)) AP_TERM_TAC)),36,40,39,88,87,85,84,91,90,94,93,111;
                          (FINITE
                           {p' | ~(if p' = p
                                   then j p' - 1 = 0
                                   else j p' = 0)} /\
                           (!p'.
                                ~(if p' = p
                                  then j p' - 1 = 0
                                  else j p' = 0)
                                ==> prime p') /\
                           p EXP (j p - 1) *
                           nproduct ({p' | ~(j p' = 0)} DELETE p)
                           (\p'.
                                if p' = p
                                then p' EXP (j p' - 1)
                                else p' EXP j p') =
                           m) /\
                          FINITE
                          {p' | ~(if p' = p
                                  then k p' - 1 = 0
                                  else k p' = 0)} /\
                          (!p'.
                               ~(if p' = p
                                 then k p' - 1 = 0
                                 else k p' = 0)
                               ==> prime p') /\
                          p EXP (k p - 1) *
                          nproduct ({p' | ~(k p' = 0)} DELETE p)
                          (\p'.
                               if p' = p
                               then p' EXP (k p' - 1)
                               else p' EXP k p') =
                          m [113]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 6 (REPEAT CONJ_TAC),36,40,39,88,87,85,84,91,90,94,93,98,99,103,107,108,112;
                          (FINITE
                           {p' | ~(if p' = p
                                   then (=) (j p' - 1)
                                   else (=) (j p'))
                                  0} /\
                           (!p'.
                                ~(if p' = p
                                  then (=) (j p' - 1)
                                  else (=) (j p'))
                                 0
                                ==> prime p') /\
                           p EXP (j p - 1) *
                           nproduct ({p' | ~(j p' = 0)} DELETE p)
                           (\p'.
                                if p' = p
                                then p' EXP (j p' - 1)
                                else p' EXP j p') =
                           m) /\
                          FINITE
                          {p' | ~(if p' = p
                                  then (=) (k p' - 1)
                                  else (=) (k p'))
                                 0} /\
                          (!p'.
                               ~(if p' = p
                                 then (=) (k p' - 1)
                                 else (=) (k p'))
                                0
                               ==> prime p') /\
                          p EXP (k p - 1) *
                          nproduct ({p' | ~(k p' = 0)} DELETE p)
                          (\p'.
                               if p' = p
                               then p' EXP (k p' - 1)
                               else p' EXP k p') =
                          m [114]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COND_RATOR]),36,40,39,88,87,85,84,91,90,94,93,113;
                          (FINITE
                           {p' | ~((if p' = p then j p' - 1 else j p') =
                                   0)} /\
                           (!p'.
                                ~((if p' = p then j p' - 1 else j p') =
                                  0)
                                ==> prime p') /\
                           p EXP (j p - 1) *
                           nproduct ({p' | ~(j p' = 0)} DELETE p)
                           (\p'.
                                p' EXP
                                (if p' = p then j p' - 1 else j p')) =
                           m) /\
                          FINITE
                          {p' | ~((if p' = p then k p' - 1 else k p') =
                                  0)} /\
                          (!p'.
                               ~((if p' = p then k p' - 1 else k p') =
                                 0)
                               ==> prime p') /\
                          p EXP (k p - 1) *
                          nproduct ({p' | ~(k p' = 0)} DELETE p)
                          (\p'.
                               p' EXP
                               (if p' = p then k p' - 1 else k p')) =
                          m [115]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [COND_RAND]),36,40,39,88,87,85,84,91,90,94,93,114;
                          !x.
                              (if x = p then j x - 1 else j x) =
                              (if x = p then k x - 1 else k x)
                              ==> j x = k x [116]
                          proof
                            let x be num;
                            x = p
                            ==> j x - 1 = (if T then k x - 1 else k x)
                            ==> j x = k x [117]
                            proof
                              assume x = p [118];
                              ~(k p = 0)
                              ==> ~(j p = 0)
                              ==> j p - 1 = k p - 1
                              ==> j p = k p [119]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),36,40,39,88,87,85,84,90,93,118;
                              j p - 1 = k p - 1 ==> j p = k p [120]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY UNDISCH_TAC
  [parse_term "~(j(p:num) = 0)"; parse_term "~(k(p:num) = 0)"]),36,40,39,88,87,85,84,91,90,94,93,118,119;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),36,40,39,88,87,85,84,91,90,94,93,118,120;
                            ~(x = p)
                            ==> j x = (if F then k x - 1 else k x)
                            ==> j x = k x [121]
                            proof
                              assume ~(x = p) [122];
                            qed
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),36,40,39,88,87,85,84,91,90,94,93,122;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),36,40,39,88,87,85,84,91,90,94,93,117,121;
                          (!x.
                               (if x = p then j x - 1 else j x) =
                               (if x = p then k x - 1 else k x))
                          ==> (!x. j x = k x) [123]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_FORALL),36,40,39,88,87,85,84,91,90,94,93,116;
                          ((FINITE
                            {p' | ~((if p' = p then j p' - 1 else j p') =
                                    0)} /\
                            (!p'.
                                 ~((if p' = p then j p' - 1 else j p') =
                                   0)
                                 ==> prime p') /\
                            p EXP (j p - 1) *
                            nproduct ({p' | ~(j p' = 0)} DELETE p)
                            (\p'.
                                 p' EXP
                                 (if p' = p then j p' - 1 else j p')) =
                            m) /\
                           FINITE
                           {p' | ~((if p' = p then k p' - 1 else k p') =
                                   0)} /\
                           (!p'.
                                ~((if p' = p then k p' - 1 else k p') =
                                  0)
                                ==> prime p') /\
                           p EXP (k p - 1) *
                           nproduct ({p' | ~(k p' = 0)} DELETE p)
                           (\p'.
                                p' EXP
                                (if p' = p then k p' - 1 else k p')) =
                           m
                           ==> (!x.
                                    (if x = p then j x - 1 else j x) =
                                    (if x = p then k x - 1 else k x)))
                          ==> (!x. j x = k x) [124]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),36,40,39,88,87,85,84,91,90,94,93,115,123;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC
  [SET_RULE
     (parse_term
        "!j k. {q | ~((if q = p then j q else k q) = 0)} DELETE p =\n          {q | ~(k q = 0)} DELETE p")]),36,40,39,88,87,85,84,91,90,94,93,124;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),36,40,39,88,87,85,84,91,90,92;
                      ~(j p = 0) /\
                      p EXP (j p - 1) *
                      nproduct ({p | ~(j p = 0)} DELETE p)
                      (\p. p EXP j p) =
                      m
                      ==> ~(k p = 0) /\
                          p EXP (k p - 1) *
                          nproduct ({p | ~(k p = 0)} DELETE p)
                          (\p. p EXP k p) =
                          m
                      ==> ((FINITE
                            {p' | ~((if p' = p then j p' - 1 else j p') =
                                    0)} /\
                            (!p'.
                                 ~((if p' = p then j p' - 1 else j p') =
                                   0)
                                 ==> prime p') /\
                            p EXP (j p - 1) *
                            nproduct
                            ({p' | ~((if p' = p then j p' - 1 else j p') =
                                     0)} DELETE
                             p)
                            (\p'.
                                 p' EXP
                                 (if p' = p then j p' - 1 else j p')) =
                            m) /\
                           FINITE
                           {p' | ~((if p' = p then k p' - 1 else k p') =
                                   0)} /\
                           (!p'.
                                ~((if p' = p then k p' - 1 else k p') =
                                  0)
                                ==> prime p') /\
                           p EXP (k p - 1) *
                           nproduct
                           ({p' | ~((if p' = p then k p' - 1 else k p') =
                                    0)} DELETE
                            p)
                           (\p'.
                                p' EXP
                                (if p' = p then k p' - 1 else k p')) =
                           m
                           ==> (!x.
                                    (if x = p then j x - 1 else j x) =
                                    (if x = p then k x - 1 else k x)))
                      ==> (!x. j x = k x) [125]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),36,40,39,88,87,85,84,89;
                      (prime p /\
                       FINITE {p | ~(j p = 0)} /\
                       (!x. x IN {p | ~(j p = 0)} ==> prime x)
                       ==> ~(j p = 0) /\
                           p EXP (j p - 1) *
                           nproduct ({p | ~(j p = 0)} DELETE p)
                           (\p. p EXP j p) =
                           m)
                      ==> (prime p /\
                           FINITE {p | ~(k p = 0)} /\
                           (!x. x IN {p | ~(k p = 0)} ==> prime x)
                           ==> ~(k p = 0) /\
                               p EXP (k p - 1) *
                               nproduct ({p | ~(k p = 0)} DELETE p)
                               (\p. p EXP k p) =
                               m)
                      ==> ((FINITE
                            {p' | ~((if p' = p then j p' - 1 else j p') =
                                    0)} /\
                            (!p'.
                                 ~((if p' = p then j p' - 1 else j p') =
                                   0)
                                 ==> prime p') /\
                            p EXP (j p - 1) *
                            nproduct
                            ({p' | ~((if p' = p then j p' - 1 else j p') =
                                     0)} DELETE
                             p)
                            (\p'.
                                 p' EXP
                                 (if p' = p then j p' - 1 else j p')) =
                            m) /\
                           FINITE
                           {p' | ~((if p' = p then k p' - 1 else k p') =
                                   0)} /\
                           (!p'.
                                ~((if p' = p then k p' - 1 else k p') =
                                  0)
                                ==> prime p') /\
                           p EXP (k p - 1) *
                           nproduct
                           ({p' | ~((if p' = p then k p' - 1 else k p') =
                                    0)} DELETE
                            p)
                           (\p'.
                                p' EXP
                                (if p' = p then k p' - 1 else k p')) =
                           m
                           ==> (!x.
                                    (if x = p then j x - 1 else j x) =
                                    (if x = p then k x - 1 else k x)))
                      ==> (!x. j x = k x) [126]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM]),36,40,39,88,87,85,84,125;
                      ((FINITE
                        {p' | ~((if p' = p then j p' - 1 else j p') =
                                0)} /\
                        (!p'.
                             ~((if p' = p then j p' - 1 else j p') = 0)
                             ==> prime p') /\
                        p EXP (j p - 1) *
                        nproduct
                        ({p' | ~((if p' = p then j p' - 1 else j p') =
                                 0)} DELETE
                         p)
                        (\p'.
                             p' EXP (if p' = p then j p' - 1 else j p')) =
                        m) /\
                       FINITE
                       {p' | ~((if p' = p then k p' - 1 else k p') = 0)} /\
                       (!p'.
                            ~((if p' = p then k p' - 1 else k p') = 0)
                            ==> prime p') /\
                       p EXP (k p - 1) *
                       nproduct
                       ({p' | ~((if p' = p then k p' - 1 else k p') =
                                0)} DELETE
                        p)
                       (\p'.
                            p' EXP (if p' = p then k p' - 1 else k p')) =
                       m
                       ==> (!x.
                                (if x = p then j x - 1 else j x) =
                                (if x = p then k x - 1 else k x)))
                      ==> (!x. j x = k x) [127]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP NPRODUCT_CANCEL_PRIME)))),36,40,39,88,87,86,85,84,83,126;
                      ((FINITE
                        {p' | ~((\i. if i = p then j i - 1 else j i) p' =
                                0)} /\
                        (!p'.
                             ~((\i. if i = p then j i - 1 else j i) p' =
                               0)
                             ==> prime p') /\
                        p EXP (\i. if i = p then j i - 1 else j i) p *
                        nproduct
                        ({p' | ~((\i. if i = p then j i - 1 else j i)
                                 p' =
                                 0)} DELETE
                         p)
                        (\p'.
                             p' EXP
                             (\i. if i = p then j i - 1 else j i) p') =
                        m) /\
                       FINITE
                       {p' | ~((\i. if i = p then k i - 1 else k i) p' =
                               0)} /\
                       (!p'.
                            ~((\i. if i = p then k i - 1 else k i) p' =
                              0)
                            ==> prime p') /\
                       p EXP (\i. if i = p then k i - 1 else k i) p *
                       nproduct
                       ({p' | ~((\i. if i = p then k i - 1 else k i) p' =
                                0)} DELETE
                        p)
                       (\p'.
                            p' EXP
                            (\i. if i = p then k i - 1 else k i) p') =
                       m
                       ==> (!x.
                                (\i. if i = p then j i - 1 else j i) x =
                                (\i. if i = p then k i - 1 else k i) x))
                      ==> (!x. j x = k x) [128]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),36,40,39,88,87,86,85,84,83,127;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  ((o) MP_TAC
     (SPECL
        [parse_term "\\i:num. if i = p then j(i) - 1 else j(i)";
        parse_term "\\i:num. if i = p then k(i) - 1 else k(i)"]))),36,40,39,80,88,87,86,85,84,83,128;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (STRIP_TAC),36,40,39,80,82;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "j:num->num"; parse_term "k:num->num"]),36,40,39,80,81;
                (!i x'.
                     (FINITE {p | ~(i p = 0)} /\
                      (!p. ~(i p = 0) ==> prime p) /\
                      p EXP i p *
                      nproduct ({p | ~(i p = 0)} DELETE p)
                      (\p. p EXP i p) =
                      m) /\
                     FINITE {p | ~(x' p = 0)} /\
                     (!p. ~(x' p = 0) ==> prime p) /\
                     p EXP x' p *
                     nproduct ({p | ~(x' p = 0)} DELETE p)
                     (\p. p EXP x' p) =
                     m
                     ==> i = x')
                ==> (!i x'.
                         (FINITE {p | ~(i p = 0)} /\
                          (!p. ~(i p = 0) ==> prime p) /\
                          p EXP i p *
                          nproduct ({p | ~(i p = 0)} DELETE p)
                          (\p. p EXP i p) =
                          p * m) /\
                         FINITE {p | ~(x' p = 0)} /\
                         (!p. ~(x' p = 0) ==> prime p) /\
                         p EXP x' p *
                         nproduct ({p | ~(x' p = 0)} DELETE p)
                         (\p. p EXP x' p) =
                         p * m
                         ==> i = x') [129]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),36,40,39,79;
                (!i x'.
                     (FINITE {p | ~(i p = 0)} /\
                      (!p. ~(i p = 0) ==> prime p) /\
                      (if ~(i p = 0) then p EXP i p else 1) *
                      nproduct ({p | ~(i p = 0)} DELETE p)
                      (\p. p EXP i p) =
                      m) /\
                     FINITE {p | ~(x' p = 0)} /\
                     (!p. ~(x' p = 0) ==> prime p) /\
                     (if ~(x' p = 0) then p EXP x' p else 1) *
                     nproduct ({p | ~(x' p = 0)} DELETE p)
                     (\p. p EXP x' p) =
                     m
                     ==> i = x')
                ==> (!i x'.
                         (FINITE {p | ~(i p = 0)} /\
                          (!p. ~(i p = 0) ==> prime p) /\
                          (if ~(i p = 0) then p EXP i p else 1) *
                          nproduct ({p | ~(i p = 0)} DELETE p)
                          (\p. p EXP i p) =
                          p * m) /\
                         FINITE {p | ~(x' p = 0)} /\
                         (!p. ~(x' p = 0) ==> prime p) /\
                         (if ~(x' p = 0) then p EXP x' p else 1) *
                         nproduct ({p | ~(x' p = 0)} DELETE p)
                         (\p. p EXP x' p) =
                         p * m
                         ==> i = x') [130]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [MESON [EXP] (parse_term "(if ~(x = 0) then p EXP x else 1) = p EXP x")]),36,40,39,129;
                (!i x'.
                     (FINITE {p | ~(i p = 0)} /\
                      (!p. ~(i p = 0) ==> prime p) /\
                      (if p IN {p | ~(i p = 0)} then p EXP i p else 1) *
                      nproduct ({p | ~(i p = 0)} DELETE p)
                      (\p. p EXP i p) =
                      m) /\
                     FINITE {p | ~(x' p = 0)} /\
                     (!p. ~(x' p = 0) ==> prime p) /\
                     (if p IN {p | ~(x' p = 0)} then p EXP x' p else 1) *
                     nproduct ({p | ~(x' p = 0)} DELETE p)
                     (\p. p EXP x' p) =
                     m
                     ==> i = x')
                ==> (!i x'.
                         (FINITE {p | ~(i p = 0)} /\
                          (!p. ~(i p = 0) ==> prime p) /\
                          (if p IN {p | ~(i p = 0)}
                           then p EXP i p
                           else 1) *
                          nproduct ({p | ~(i p = 0)} DELETE p)
                          (\p. p EXP i p) =
                          p * m) /\
                         FINITE {p | ~(x' p = 0)} /\
                         (!p. ~(x' p = 0) ==> prime p) /\
                         (if p IN {p | ~(x' p = 0)}
                          then p EXP x' p
                          else 1) *
                         nproduct ({p | ~(x' p = 0)} DELETE p)
                         (\p. p EXP x' p) =
                         p * m
                         ==> i = x') [131]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN_ELIM_THM]),36,40,39,130;
                (!i x'.
                     (FINITE {p | ~(i p = 0)} /\
                      (!p. ~(i p = 0) ==> prime p) /\
                      (if FINITE {p | ~(i p = 0)}
                       then (if p IN {p | ~(i p = 0)}
                             then (\p. p EXP i p) p
                             else 1) *
                            nproduct ({p | ~(i p = 0)} DELETE p)
                            (\p. p EXP i p)
                       else nproduct {p | ~(i p = 0)} (\p. p EXP i p)) =
                      m) /\
                     FINITE {p | ~(x' p = 0)} /\
                     (!p. ~(x' p = 0) ==> prime p) /\
                     (if FINITE {p | ~(x' p = 0)}
                      then (if p IN {p | ~(x' p = 0)}
                            then (\p. p EXP x' p) p
                            else 1) *
                           nproduct ({p | ~(x' p = 0)} DELETE p)
                           (\p. p EXP x' p)
                      else nproduct {p | ~(x' p = 0)} (\p. p EXP x' p)) =
                     m
                     ==> i = x')
                ==> (!i x'.
                         (FINITE {p | ~(i p = 0)} /\
                          (!p. ~(i p = 0) ==> prime p) /\
                          (if FINITE {p | ~(i p = 0)}
                           then (if p IN {p | ~(i p = 0)}
                                 then (\p. p EXP i p) p
                                 else 1) *
                                nproduct ({p | ~(i p = 0)} DELETE p)
                                (\p. p EXP i p)
                           else nproduct {p | ~(i p = 0)}
                                (\p. p EXP i p)) =
                          p * m) /\
                         FINITE {p | ~(x' p = 0)} /\
                         (!p. ~(x' p = 0) ==> prime p) /\
                         (if FINITE {p | ~(x' p = 0)}
                          then (if p IN {p | ~(x' p = 0)}
                                then (\p. p EXP x' p) p
                                else 1) *
                               nproduct ({p | ~(x' p = 0)} DELETE p)
                               (\p. p EXP x' p)
                          else nproduct {p | ~(x' p = 0)}
                               (\p. p EXP x' p)) =
                         p * m
                         ==> i = x') [132]
                  by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [TAUT
     (parse_term
        "p /\\ q /\\ ((if p then x else y) = z) <=> p /\\ q /\\ x = z")])),36,40,39,131;
                (!f s.
                     nproduct s f =
                     (if FINITE s
                      then (if p IN s then f p else 1) *
                           nproduct (s DELETE p) f
                      else nproduct s f))
                ==> (!i x'.
                         (FINITE {p | ~(i p = 0)} /\
                          (!p. ~(i p = 0) ==> prime p) /\
                          nproduct {p | ~(i p = 0)} (\p. p EXP i p) = m) /\
                         FINITE {p | ~(x' p = 0)} /\
                         (!p. ~(x' p = 0) ==> prime p) /\
                         nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) =
                         m
                         ==> i = x')
                ==> (!i x'.
                         (FINITE {p | ~(i p = 0)} /\
                          (!p. ~(i p = 0) ==> prime p) /\
                          nproduct {p | ~(i p = 0)} (\p. p EXP i p) =
                          p * m) /\
                         FINITE {p | ~(x' p = 0)} /\
                         (!p. ~(x' p = 0) ==> prime p) /\
                         nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) =
                         p * m
                         ==> i = x') [133]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (fun th -> ONCE_REWRITE_TAC [th])),36,40,39,132;
                (!i x'.
                     (FINITE {p | ~(i p = 0)} /\
                      (!p. ~(i p = 0) ==> prime p) /\
                      nproduct {p | ~(i p = 0)} (\p. p EXP i p) = m) /\
                     FINITE {p | ~(x' p = 0)} /\
                     (!p. ~(x' p = 0) ==> prime p) /\
                     nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) = m
                     ==> i = x')
                ==> (!i x'.
                         (FINITE {p | ~(i p = 0)} /\
                          (!p. ~(i p = 0) ==> prime p) /\
                          nproduct {p | ~(i p = 0)} (\p. p EXP i p) =
                          p * m) /\
                         FINITE {p | ~(x' p = 0)} /\
                         (!p. ~(x' p = 0) ==> prime p) /\
                         nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) =
                         p * m
                         ==> i = x') [134]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (ISPEC (parse_term "p:num") NPRODUCT_SPLITOFF_HACK)),36,40,39,133;
                ((?i.
                      FINITE {p | ~(i p = 0)} /\
                      (!p. ~(i p = 0) ==> prime p) /\
                      nproduct {p | ~(i p = 0)} (\p. p EXP i p) = m)
                 ==> (?i.
                          FINITE {p | ~(i p = 0)} /\
                          (!p. ~(i p = 0) ==> prime p) /\
                          nproduct {p | ~(i p = 0)} (\p. p EXP i p) =
                          p * m)) /\
                ((!i x'.
                      (FINITE {p | ~(i p = 0)} /\
                       (!p. ~(i p = 0) ==> prime p) /\
                       nproduct {p | ~(i p = 0)} (\p. p EXP i p) = m) /\
                      FINITE {p | ~(x' p = 0)} /\
                      (!p. ~(x' p = 0) ==> prime p) /\
                      nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) = m
                      ==> i = x')
                 ==> (!i x'.
                          (FINITE {p | ~(i p = 0)} /\
                           (!p. ~(i p = 0) ==> prime p) /\
                           nproduct {p | ~(i p = 0)} (\p. p EXP i p) =
                           p * m) /\
                          FINITE {p | ~(x' p = 0)} /\
                          (!p. ~(x' p = 0) ==> prime p) /\
                          nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) =
                          p * m
                          ==> i = x')) [135]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (CONJ_TAC),36,40,39,78,134;
                (?i.
                     FINITE {p | ~(i p = 0)} /\
                     (!p. ~(i p = 0) ==> prime p) /\
                     nproduct {p | ~(i p = 0)} (\p. p EXP i p) = m) /\
                (!i x'.
                     (FINITE {p | ~(i p = 0)} /\
                      (!p. ~(i p = 0) ==> prime p) /\
                      nproduct {p | ~(i p = 0)} (\p. p EXP i p) = m) /\
                     FINITE {p | ~(x' p = 0)} /\
                     (!p. ~(x' p = 0) ==> prime p) /\
                     nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) = m
                     ==> i = x')
                ==> (?i.
                         FINITE {p | ~(i p = 0)} /\
                         (!p. ~(i p = 0) ==> prime p) /\
                         nproduct {p | ~(i p = 0)} (\p. p EXP i p) =
                         p * m) /\
                    (!i x'.
                         (FINITE {p | ~(i p = 0)} /\
                          (!p. ~(i p = 0) ==> prime p) /\
                          nproduct {p | ~(i p = 0)} (\p. p EXP i p) =
                          p * m) /\
                         FINITE {p | ~(x' p = 0)} /\
                         (!p. ~(x' p = 0) ==> prime p) /\
                         nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) =
                         p * m
                         ==> i = x') [136]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MONO_AND),36,40,39,135;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),36,40,39,136;
            qed
              by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC)),37,36,38;
            (~(m = 0)
             ==> (?i.
                      FINITE {p | ~(i p = 0)} /\
                      (!p. ~(i p = 0) ==> prime p) /\
                      nproduct {p | ~(i p = 0)} (\p. p EXP i p) = m) /\
                 (!i x'.
                      (FINITE {p | ~(i p = 0)} /\
                       (!p. ~(i p = 0) ==> prime p) /\
                       nproduct {p | ~(i p = 0)} (\p. p EXP i p) = m) /\
                      FINITE {p | ~(x' p = 0)} /\
                      (!p. ~(x' p = 0) ==> prime p) /\
                      nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) = m
                      ==> i = x'))
            ==> (?i.
                     FINITE {p | ~(i p = 0)} /\
                     (!p. ~(i p = 0) ==> prime p) /\
                     nproduct {p | ~(i p = 0)} (\p. p EXP i p) = p * m) /\
                (!i x'.
                     (FINITE {p | ~(i p = 0)} /\
                      (!p. ~(i p = 0) ==> prime p) /\
                      nproduct {p | ~(i p = 0)} (\p. p EXP i p) = p * m) /\
                     FINITE {p | ~(x' p = 0)} /\
                     (!p. ~(x' p = 0) ==> prime p) /\
                     nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) =
                     p * m
                     ==> i = x') [137]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [MULT_EQ_0; DE_MORGAN_THM])),32,31,35;
            (m < p * m
             ==> ~(m = 0)
             ==> (?i.
                      FINITE {p | ~(i p = 0)} /\
                      (!p. ~(i p = 0) ==> prime p) /\
                      nproduct {p | ~(i p = 0)} (\p. p EXP i p) = m) /\
                 (!i x'.
                      (FINITE {p | ~(i p = 0)} /\
                       (!p. ~(i p = 0) ==> prime p) /\
                       nproduct {p | ~(i p = 0)} (\p. p EXP i p) = m) /\
                      FINITE {p | ~(x' p = 0)} /\
                      (!p. ~(x' p = 0) ==> prime p) /\
                      nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) = m
                      ==> i = x'))
            ==> (?i.
                     FINITE {p | ~(i p = 0)} /\
                     (!p. ~(i p = 0) ==> prime p) /\
                     nproduct {p | ~(i p = 0)} (\p. p EXP i p) = p * m) /\
                (!i x'.
                     (FINITE {p | ~(i p = 0)} /\
                      (!p. ~(i p = 0) ==> prime p) /\
                      nproduct {p | ~(i p = 0)} (\p. p EXP i p) = p * m) /\
                     FINITE {p | ~(x' p = 0)} /\
                     (!p. ~(x' p = 0) ==> prime p) /\
                     nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) =
                     p * m
                     ==> i = x') [138]
              by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),32,31,34,137;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "m:num")))),33,32,31,138;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)),5,4,30;
        !p x.
            prime p /\ n = p * x
            ==> (?i.
                     FINITE {p | ~(i p = 0)} /\
                     (!p. ~(i p = 0) ==> prime p) /\
                     nproduct {p | ~(i p = 0)} (\p. p EXP i p) = n) /\
                (!i x'.
                     (FINITE {p | ~(i p = 0)} /\
                      (!p. ~(i p = 0) ==> prime p) /\
                      nproduct {p | ~(i p = 0)} (\p. p EXP i p) = n) /\
                     FINITE {p | ~(x' p = 0)} /\
                     (!p. ~(x' p = 0) ==> prime p) /\
                     nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) = n
                     ==> i = x') [139]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "p:num"; parse_term "m:num"]),5,4,29;
        (?p. prime p /\ num_divides p n)
        ==> (?i.
                 FINITE {p | ~(i p = 0)} /\
                 (!p. ~(i p = 0) ==> prime p) /\
                 nproduct {p | ~(i p = 0)} (\p. p EXP i p) = n) /\
            (!i x'.
                 (FINITE {p | ~(i p = 0)} /\
                  (!p. ~(i p = 0) ==> prime p) /\
                  nproduct {p | ~(i p = 0)} (\p. p EXP i p) = n) /\
                 FINITE {p | ~(x' p = 0)} /\
                 (!p. ~(x' p = 0) ==> prime p) /\
                 nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) = n
                 ==> i = x') [140]
          by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [divides; RIGHT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM]),5,4,139;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (MATCH_MP PRIME_FACTOR))),5,4,28,140;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "n = 1")),5,4,6,27;
  qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT DISCH_TAC),3;
  !n.
      ~(n = 0)
      ==> (?i.
               FINITE {p | ~(i p = 0)} /\
               (!p. ~(i p = 0) ==> prime p) /\
               nproduct {p | ~(i p = 0)} (\p. p EXP i p) = n) /\
          (!i x'.
               (FINITE {p | ~(i p = 0)} /\
                (!p. ~(i p = 0) ==> prime p) /\
                nproduct {p | ~(i p = 0)} (\p. p EXP i p) = n) /\
               FINITE {p | ~(x' p = 0)} /\
               (!p. ~(x' p = 0) ==> prime p) /\
               nproduct {p | ~(x' p = 0)} (\p. p EXP x' p) = n
               ==> i = x') [141]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),2;
  !n.
      ~(n = 0)
      ==> (?!i.
               FINITE {p | ~(i p = 0)} /\
               (!p. ~(i p = 0) ==> prime p) /\
               nproduct {p | ~(i p = 0)} (\p. p EXP i p) = n) [142]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXISTS_UNIQUE_THM]),141;
qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC
  [ARITH_RULE (parse_term "n = nproduct s f <=> nproduct s f = n")]),142;
|miz}));;

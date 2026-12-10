(* ========================================================================= *)
(* Properties of the lexicographic path order.                               *)
(* ========================================================================= *)

let ITLIST_ADD_1_POS = Miz3_inline.prove
 (`!l. 0 < ITLIST (+) l 1`,
  ("@binding:Logic/lpo.ml:5:4:ITLIST_ADD_1_POS:0", {miz|!(l:(num)list).
    0 <
    (ITLIST:(num->num->num)->(num)list->num->num) ((+):num->num->num)
    (l:(num)list)
    1 [1]
proof
  0 <
  (ITLIST:(num->num->num)->(num)list->num->num) ((+):num->num->num) []
  1 [2] by REWRITE_TAC [ITLIST; ARITH];
  !(h:num) (t:(num)list).
      0 <
      (ITLIST:(num->num->num)->(num)list->num->num) ((+):num->num->num)
      (t:(num)list)
      1
      ==> 0 <
          (ITLIST:(num->num->num)->(num)list->num->num)
          ((+):num->num->num)
          ((CONS:num->(num)list->(num)list) (h:num) (t:(num)list))
          1 [3]
  proof
    let h be num;
    let t be (num)list;
    assume 0 <
           (ITLIST:(num->num->num)->(num)list->num->num)
           ((+):num->num->num)
           (t:(num)list)
           1 [4];
    0 <
    (ITLIST:(num->num->num)->(num)list->num->num) ((+):num->num->num)
    (t:(num)list)
    1
    ==> 0 <
        (h:num) +
        (ITLIST:(num->num->num)->(num)list->num->num)
        ((+):num->num->num)
        (t:(num)list)
        1 [5] from ARITH_TAC;
    0 <
    (h:num) +
    (ITLIST:(num->num->num)->(num)list->num->num) ((+):num->num->num)
    (t:(num)list)
    1 [6] by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ITLIST; ARITH]),4,6;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let FVT_FUN_EMPTY = Miz3_inline.prove
 (`!f a args. MEM a args /\ (FVT(Fn f args) = {}) ==> (FVT a = {})`,
  ("@binding:Logic/lpo.ml:10:4:FVT_FUN_EMPTY:0", {miz|!(f:num) (a:term) (args:(term)list).
    (MEM:term->(term)list->bool) (a:term) (args:(term)list) /\
    (FVT:term->num->bool)
    ((Fn:num->(term)list->term) (f:num) (args:(term)list)) =
    {}
    ==> (FVT:term->num->bool) (a:term) = {} [1]
proof
  !(a:term) (args:(term)list).
      (MEM:term->(term)list->bool) (a:term) (args:(term)list) /\
      (!(x:num).
           ~(?(x':num->bool).
                 (x:num) IN (x':num->bool) /\
                 (?(x:term).
                      (MEM:term->(term)list->bool) (x:term)
                      (args:(term)list) /\
                      (!(x'':num).
                           ((x'':num) IN (x':num->bool)) =
                           ((x'':num) IN
                            (FVT:term->num->bool) (x:term))))))
      ==> (!(x:num). ~((x:num) IN (FVT:term->num->bool) (a:term))) [2]
    by MESON_TAC [];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [FVT; EXTENSION; NOT_IN_EMPTY; IN_LIST_UNION; MEM_MAP; GSYM EX_MEM; o_THM]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Notion of an *element* being nonwellfounded: can start a dchain.          *)
(* ------------------------------------------------------------------------- *)

let NONWF = new_definition
  `NONWF(R) a <=> ?s:num->A. (s 0 = a) /\ (!n. R (s(SUC n)) (s n))`;;

let WF_NONWF = Miz3_inline.prove
 (`WF(R) <=> !a. ~(NONWF(R) a)`,
  ("@binding:Logic/lpo.ml:22:4:WF_NONWF:0", {miz|parameter R be ?249996->?249996->bool;
(WF:(?249996->?249996->bool)->bool) (R:?249996->?249996->bool) =
(!(a:?249996).
     ~(NONWF:(?249996->?249996->bool)->?249996->bool)
      (R:?249996->?249996->bool)
      (a:?249996)) [1]
proof
  ~(?(s:num->?249996).
        !(n:num).
            (R:?249996->?249996->bool)
            ((s:num->?249996) ((SUC:num->num) (n:num)))
            ((s:num->?249996) (n:num))) =
  (!(a:?249996).
       ~(?(s:num->?249996).
             (s:num->?249996) 0 = (a:?249996) /\
             (!(n:num).
                  (R:?249996->?249996->bool)
                  ((s:num->?249996) ((SUC:num->num) (n:num)))
                  ((s:num->?249996) (n:num))))) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WF_DCHAIN; NONWF]),2;
|miz}));;

let NONWF_SUCCESSOR = Miz3_inline.prove
 (`!R a:A b. NONWF(R) b /\ R b a ==> NONWF(R) a`,
  ("@binding:Logic/lpo.ml:26:4:NONWF_SUCCESSOR:0", {miz|!(R:A->A->bool) (a:A) (b:A).
    (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (b:A) /\
    (R:A->A->bool) (b:A) (a:A)
    ==> (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (a:A) [1]
proof
  !(b:A) (a:A) (R:A->A->bool).
      (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (b:A) /\
      (R:A->A->bool) (b:A) (a:A)
      ==> (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (a:A) [2]
  proof
    let b a be A;
    let R be A->A->bool;
    (R:A->A->bool) (b:A) (a:A)
    ==> (?(s:num->A).
             (s:num->A) 0 = (b:A) /\
             (!(n:num).
                  (R:A->A->bool) ((s:num->A) ((SUC:num->num) (n:num)))
                  ((s:num->A) (n:num))))
    ==> (?(s:num->A).
             (s:num->A) 0 = (a:A) /\
             (!(n:num).
                  (R:A->A->bool) ((s:num->A) ((SUC:num->num) (n:num)))
                  ((s:num->A) (n:num)))) [3]
    proof
      assume (R:A->A->bool) (b:A) (a:A) [4];
      !(s:num->A).
          (!(n:num).
               (R:A->A->bool) ((s:num->A) ((SUC:num->num) (n:num)))
               ((s:num->A) (n:num)))
          ==> (s:num->A) 0 = (b:A)
          ==> (?(s:num->A).
                   (s:num->A) 0 = (a:A) /\
                   (!(n:num).
                        (R:A->A->bool)
                        ((s:num->A) ((SUC:num->num) (n:num)))
                        ((s:num->A) (n:num)))) [5]
      proof
        let s be num->A;
        assume !(n:num).
                   (R:A->A->bool) ((s:num->A) ((SUC:num->num) (n:num)))
                   ((s:num->A) (n:num)) [6];
        assume (s:num->A) 0 = (b:A) [7];
        !(n:num).
            (R:A->A->bool) ((s:num->A) ((SUC:num->num) (n:num) - 1))
            (if (n:num) = 0 then (a:A) else (s:num->A) ((n:num) - 1)) [8]
        proof
          let n be num;
          (n:num) = 0
          ==> (R:A->A->bool) ((s:num->A) ((SUC:num->num) (n:num) - 1))
              (a:A) [9]
          proof
            assume (n:num) = 0 [10];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [ARITH]),4,7,6,10;
          ~((n:num) = 0)
          ==> (R:A->A->bool) ((s:num->A) ((SUC:num->num) (n:num) - 1))
              ((s:num->A) ((n:num) - 1)) [11]
          proof
            assume ~((n:num) = 0) [12];
            (R:A->A->bool) ((s:num->A) ((SUC:num->num) (n:num) - 1))
            ((s:num->A) ((n:num) - 1)) [13]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC
  [ARITH_RULE (parse_term "~(n = 0) ==> (SUC n - 1 = SUC(n - 1))")]),4,7,6,12;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ARITH]),4,7,6,12,13;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (COND_CASES_TAC),4,7,6,9,11;
        (\(n:num).
             if (n:num) = 0 then (a:A) else (s:num->A) ((n:num) - 1))
        0 =
        (a:A) /\
        (!(n:num).
             (R:A->A->bool)
             ((\(n:num).
                   if (n:num) = 0
                   then (a:A)
                   else (s:num->A) ((n:num) - 1))
             ((SUC:num->num) (n:num)))
             ((\(n:num).
                   if (n:num) = 0
                   then (a:A)
                   else (s:num->A) ((n:num) - 1))
             (n:num))) [14]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [NOT_SUC])),4,7,6,8;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "\\n. if n = 0 then a:A else s(n - 1)")),4,7,6,14;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:num->A") STRIP_ASSUME_TAC)),4,5;
    (?(s:num->A).
         (s:num->A) 0 = (b:A) /\
         (!(n:num).
              (R:A->A->bool) ((s:num->A) ((SUC:num->num) (n:num)))
              ((s:num->A) (n:num)))) /\
    (R:A->A->bool) (b:A) (a:A)
    ==> (?(s:num->A).
             (s:num->A) 0 = (a:A) /\
             (!(n:num).
                  (R:A->A->bool) ((s:num->A) ((SUC:num->num) (n:num)))
                  ((s:num->A) (n:num)))) [15]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NONWF]),15;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let WF_NONWF = Miz3_inline.prove
 (`WF(\x:A y. R x y /\ ~(NONWF(R) y))`,
  ("@binding:Logic/lpo.ml:36:4:WF_NONWF:0", {miz|parameter R be A->A->bool;
(WF:(A->A->bool)->bool)
(\(x:A) (y:A).
     (R:A->A->bool) (x:A) (y:A) /\
     ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (y:A)) [1]
proof
  !(s:num->A).
      (!(n:num).
           (R:A->A->bool) ((s:num->A) ((SUC:num->num) (n:num)))
           ((s:num->A) (n:num)) /\
           ~(?(s':num->A).
                 (s':num->A) 0 = (s:num->A) (n:num) /\
                 (!(n:num).
                      (R:A->A->bool)
                      ((s':num->A) ((SUC:num->num) (n:num)))
                      ((s':num->A) (n:num)))))
      ==> (F:bool) [2]
  proof
    let s be num->A;
    (!(n:num).
         (R:A->A->bool) ((s:num->A) ((SUC:num->num) (n:num)))
         ((s:num->A) (n:num)))
    ==> (!(n:num).
             ~(?(s':num->A).
                   (s':num->A) 0 = (s:num->A) (n:num) /\
                   (!(n:num).
                        (R:A->A->bool)
                        ((s':num->A) ((SUC:num->num) (n:num)))
                        ((s':num->A) (n:num)))))
    ==> (F:bool) [3]
    proof
      assume !(n:num).
                 (R:A->A->bool) ((s:num->A) ((SUC:num->num) (n:num)))
                 ((s:num->A) (n:num)) [4];
      (s:num->A) 0 = (s:num->A) 0 /\
      (!(n:num).
           (R:A->A->bool) ((s:num->A) ((SUC:num->num) (n:num)))
           ((s:num->A) (n:num))) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC []),4;
      ?(s':num->A).
          (s':num->A) 0 = (s:num->A) 0 /\
          (!(n:num).
               (R:A->A->bool) ((s':num->A) ((SUC:num->num) (n:num)))
               ((s':num->A) (n:num))) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "s:num->A")),4,5;
      ~(?(s':num->A).
            (s':num->A) 0 = (s:num->A) 0 /\
            (!(n:num).
                 (R:A->A->bool) ((s':num->A) ((SUC:num->num) (n:num)))
                 ((s':num->A) (n:num))))
      ==> (F:bool) [7] by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC []),4,6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "0")))),4,7;
    ~((!(n:num).
           (R:A->A->bool) ((s:num->A) ((SUC:num->num) (n:num)))
           ((s:num->A) (n:num))) /\
      (!(n:num).
           ~(?(s':num->A).
                 (s':num->A) 0 = (s:num->A) (n:num) /\
                 (!(n:num).
                      (R:A->A->bool)
                      ((s':num->A) ((SUC:num->num) (n:num)))
                      ((s':num->A) (n:num)))))) [8]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FORALL_AND_THM]),8;
  ~(?(s:num->A).
        !(n:num).
            (R:A->A->bool) ((s:num->A) ((SUC:num->num) (n:num)))
            ((s:num->A) (n:num)) /\
            ~(?(s':num->A).
                  (s':num->A) 0 = (s:num->A) (n:num) /\
                  (!(n:num).
                       (R:A->A->bool)
                       ((s':num->A) ((SUC:num->num) (n:num)))
                       ((s':num->A) (n:num))))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:num->A") MP_TAC)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WF_DCHAIN; NONWF]),9;
|miz}));;

let NONWF_INDUCT = Miz3_inline.prove
 (`(!a. ~(NONWF(R) a) /\ (!b. R b a ==> P(b)) ==> P(a))
   ==> !x. ~(NONWF(R) x) ==> P(x)`,
  ("@binding:Logic/lpo.ml:45:4:NONWF_INDUCT:0", {miz|parameter R be ?250116->?250116->bool;
parameter P be ?250116->bool;
(!(a:?250116).
     ~(NONWF:(?250116->?250116->bool)->?250116->bool)
      (R:?250116->?250116->bool)
      (a:?250116) /\
     (!(b:?250116).
          (R:?250116->?250116->bool) (b:?250116) (a:?250116)
          ==> (P:?250116->bool) (b:?250116))
     ==> (P:?250116->bool) (a:?250116))
==> (!(x:?250116).
         ~(NONWF:(?250116->?250116->bool)->?250116->bool)
          (R:?250116->?250116->bool)
          (x:?250116)
         ==> (P:?250116->bool) (x:?250116)) [1]
proof
  assume !(a:?250116).
             ~(NONWF:(?250116->?250116->bool)->?250116->bool)
              (R:?250116->?250116->bool)
              (a:?250116) /\
             (!(b:?250116).
                  (R:?250116->?250116->bool) (b:?250116) (a:?250116)
                  ==> (P:?250116->bool) (b:?250116))
             ==> (P:?250116->bool) (a:?250116) [2];
  !(x:?250116).
      (!(y:?250116).
           (R:?250116->?250116->bool) (y:?250116) (x:?250116) /\
           ~(NONWF:(?250116->?250116->bool)->?250116->bool)
            (R:?250116->?250116->bool)
            (x:?250116)
           ==> ~(NONWF:(?250116->?250116->bool)->?250116->bool)
                (R:?250116->?250116->bool)
                (y:?250116)
           ==> (P:?250116->bool) (y:?250116))
      ==> ~(NONWF:(?250116->?250116->bool)->?250116->bool)
           (R:?250116->?250116->bool)
           (x:?250116)
      ==> (P:?250116->bool) (x:?250116) [3]
    by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [NONWF_SUCCESSOR]),2;
  !(x:?250116).
      (!(y:?250116).
           (\(x:?250116) (y:?250116).
                (R:?250116->?250116->bool) (x:?250116) (y:?250116) /\
                ~(NONWF:(?250116->?250116->bool)->?250116->bool)
                 (R:?250116->?250116->bool)
                 (y:?250116))
           (y:?250116)
           (x:?250116)
           ==> ~(NONWF:(?250116->?250116->bool)->?250116->bool)
                (R:?250116->?250116->bool)
                (y:?250116)
           ==> (P:?250116->bool) (y:?250116))
      ==> ~(NONWF:(?250116->?250116->bool)->?250116->bool)
           (R:?250116->?250116->bool)
           (x:?250116)
      ==> (P:?250116->bool) (x:?250116) [4]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [])),2,3;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (MATCH_MP (fst (EQ_IMP_RULE WF_IND)) WF_NONWF)),2,4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* General result on "minimal" infinite descending chains.                   *)
(* ------------------------------------------------------------------------- *)

let WF_MINIMAL_STEP = Miz3_inline.prove
 (`!m:A->num a.
        NONWF(R) a
        ==> ?b. NONWF(R) b /\ R b a /\
                (!c. NONWF(R) c /\ R c a ==> m(b) <= m(c))`,
  ("@binding:Logic/lpo.ml:56:4:WF_MINIMAL_STEP:0", {miz|parameter R be A->A->bool;
!(m:A->num) (a:A).
    (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (a:A)
    ==> (?(b:A).
             (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (b:A) /\
             (R:A->A->bool) (b:A) (a:A) /\
             (!(c:A).
                  (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (c:A) /\
                  (R:A->A->bool) (c:A) (a:A)
                  ==> (m:A->num) (b:A) <= (m:A->num) (c:A))) [1]
proof
  !(a:A) (m:A->num).
      (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (a:A)
      ==> (?(b:A).
               (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (b:A) /\
               (R:A->A->bool) (b:A) (a:A) /\
               (!(c:A).
                    (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (c:A) /\
                    (R:A->A->bool) (c:A) (a:A)
                    ==> (m:A->num) (b:A) <= (m:A->num) (c:A))) [2]
  proof
    let a be A;
    let m be A->num;
    assume (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (a:A) [3];
    (?(n:num).
         (?(c:A).
              (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (c:A) /\
              (R:A->A->bool) (c:A) (a:A) /\
              (m:A->num) (c:A) = (n:num)) /\
         (!(m':num).
              (m':num) < (n:num)
              ==> ~(?(c:A).
                        (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                        (c:A) /\
                        (R:A->A->bool) (c:A) (a:A) /\
                        (m:A->num) (c:A) = (m':num))))
    ==> (?(b:A).
             (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (b:A) /\
             (R:A->A->bool) (b:A) (a:A) /\
             (!(c:A).
                  (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (c:A) /\
                  (R:A->A->bool) (c:A) (a:A)
                  ==> (m:A->num) (b:A) <= (m:A->num) (c:A))) [4]
      by MIZ3_HOL_CONTEXT [""] (MESON_TAC [NOT_LT]),3;
    !(s:num->A).
        (!(n:num).
             (R:A->A->bool) ((s:num->A) ((SUC:num->num) (n:num)))
             ((s:num->A) (n:num)))
        ==> (s:num->A) 0 = (a:A)
        ==> (?(n:num) (c:A).
                 (?(s:num->A).
                      (s:num->A) 0 = (c:A) /\
                      (!(n:num).
                           (R:A->A->bool)
                           ((s:num->A) ((SUC:num->num) (n:num)))
                           ((s:num->A) (n:num)))) /\
                 (R:A->A->bool) (c:A) (a:A) /\
                 (m:A->num) (c:A) = (n:num)) [5]
    proof
      let s be num->A;
      assume !(n:num).
                 (R:A->A->bool) ((s:num->A) ((SUC:num->num) (n:num)))
                 ((s:num->A) (n:num)) [6];
      assume (s:num->A) 0 = (a:A) [7];
      (R:A->A->bool) ((s:num->A) 1) (a:A) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [num_CONV (parse_term "1")]),7,6;
      ((\(n:num). (s:num->A) ((SUC:num->num) (n:num))) 0 = (s:num->A) 1 /\
       (!(n:num).
            (R:A->A->bool)
            ((\(n:num). (s:num->A) ((SUC:num->num) (n:num)))
            ((SUC:num->num) (n:num)))
            ((\(n:num). (s:num->A) ((SUC:num->num) (n:num))) (n:num)))) /\
      (R:A->A->bool) ((s:num->A) 1) (a:A) [9]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [ARITH])),7,6,8;
      ?(s':num->A).
          ((s':num->A) 0 = (s:num->A) 1 /\
           (!(n:num).
                (R:A->A->bool) ((s':num->A) ((SUC:num->num) (n:num)))
                ((s':num->A) (n:num)))) /\
          (R:A->A->bool) ((s:num->A) 1) (a:A) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "\\n. s(SUC n):A")),7,6,9;
      (?(s':num->A).
           (s':num->A) 0 = (s:num->A) 1 /\
           (!(n:num).
                (R:A->A->bool) ((s':num->A) ((SUC:num->num) (n:num)))
                ((s':num->A) (n:num)))) /\
      (R:A->A->bool) ((s:num->A) 1) (a:A) /\
      (m:A->num) ((s:num->A) 1) = (m:A->num) ((s:num->A) 1) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LEFT_AND_EXISTS_THM]),7,6,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "(m:A->num) (s 1)"; parse_term "(s:num->A) 1"]),7,6,11;
    (?(s:num->A).
         (s:num->A) 0 = (a:A) /\
         (!(n:num).
              (R:A->A->bool) ((s:num->A) ((SUC:num->num) (n:num)))
              ((s:num->A) (n:num))))
    ==> (?(n:num) (c:A).
             (?(s:num->A).
                  (s:num->A) 0 = (c:A) /\
                  (!(n:num).
                       (R:A->A->bool)
                       ((s:num->A) ((SUC:num->num) (n:num)))
                       ((s:num->A) (n:num)))) /\
             (R:A->A->bool) (c:A) (a:A) /\
             (m:A->num) (c:A) = (n:num)) [12]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "s:num->A") STRIP_ASSUME_TAC)),5;
    (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (a:A)
    ==> (?(n:num) (c:A).
             (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (c:A) /\
             (R:A->A->bool) (c:A) (a:A) /\
             (m:A->num) (c:A) = (n:num)) [13]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NONWF]),12;
    ?(n:num) (c:A).
        (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (c:A) /\
        (R:A->A->bool) (c:A) (a:A) /\
        (m:A->num) (c:A) = (n:num) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),3,13;
    ((?(n:num).
          (?(c:A).
               (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (c:A) /\
               (R:A->A->bool) (c:A) (a:A) /\
               (m:A->num) (c:A) = (n:num)) /\
          (!(m':num).
               (m':num) < (n:num)
               ==> ~(?(c:A).
                         (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                         (c:A) /\
                         (R:A->A->bool) (c:A) (a:A) /\
                         (m:A->num) (c:A) = (m':num))))
     ==> (?(b:A).
              (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (b:A) /\
              (R:A->A->bool) (b:A) (a:A) /\
              (!(c:A).
                   (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (c:A) /\
                   (R:A->A->bool) (c:A) (a:A)
                   ==> (m:A->num) (b:A) <= (m:A->num) (c:A)))) /\
    (?(n:num) (c:A).
         (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (c:A) /\
         (R:A->A->bool) (c:A) (a:A) /\
         (m:A->num) (c:A) = (n:num)) [15]
      by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),3,4,14;
    ((?(n:num).
          (\(n:num).
               ?(c:A).
                   (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (c:A) /\
                   (R:A->A->bool) (c:A) (a:A) /\
                   (m:A->num) (c:A) = (n:num))
          (n:num) /\
          (!(m':num).
               (m':num) < (n:num)
               ==> ~(\(n:num).
                         ?(c:A).
                             (NONWF:(A->A->bool)->A->bool)
                             (R:A->A->bool)
                             (c:A) /\
                             (R:A->A->bool) (c:A) (a:A) /\
                             (m:A->num) (c:A) = (n:num))
                    (m':num)))
     ==> (?(b:A).
              (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (b:A) /\
              (R:A->A->bool) (b:A) (a:A) /\
              (!(c:A).
                   (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (c:A) /\
                   (R:A->A->bool) (c:A) (a:A)
                   ==> (m:A->num) (b:A) <= (m:A->num) (c:A)))) /\
    (?(n:num).
         (\(n:num).
              ?(c:A).
                  (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (c:A) /\
                  (R:A->A->bool) (c:A) (a:A) /\
                  (m:A->num) (c:A) = (n:num))
         (n:num)) [16]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [])),3,15;
    (?(n:num).
         (\(n:num).
              ?(c:A).
                  (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (c:A) /\
                  (R:A->A->bool) (c:A) (a:A) /\
                  (m:A->num) (c:A) = (n:num))
         (n:num)) =
    (?(n:num).
         (\(n:num).
              ?(c:A).
                  (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (c:A) /\
                  (R:A->A->bool) (c:A) (a:A) /\
                  (m:A->num) (c:A) = (n:num))
         (n:num) /\
         (!(m':num).
              (m':num) < (n:num)
              ==> ~(\(n:num).
                        ?(c:A).
                            (NONWF:(A->A->bool)->A->bool)
                            (R:A->A->bool)
                            (c:A) /\
                            (R:A->A->bool) (c:A) (a:A) /\
                            (m:A->num) (c:A) = (n:num))
                   (m':num)))
    ==> (?(b:A).
             (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (b:A) /\
             (R:A->A->bool) (b:A) (a:A) /\
             (!(c:A).
                  (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (c:A) /\
                  (R:A->A->bool) (c:A) (a:A)
                  ==> (m:A->num) (b:A) <= (m:A->num) (c:A))) [17]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (TAUT (parse_term "(b ==> c) /\\ a ==> (a <=> b) ==> c")))),3,16;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPEC (parse_term "\\n. ?c. NONWF(R) c /\\ R c a /\\ ((m:A->num)(c) = n)")
     num_WOP)),3,17;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

let WF_MINIMAL_DCHAIN = Miz3_inline.prove
 (`!m:A->num.
     WF(R) <=> ~(?t. (!n. R (t(SUC n)) (t n)) /\
                     (!s. NONWF(R) s ==> m(t 0) <= m(s)) /\
                     (!n s. NONWF(R) s /\ R s (t n) ==> m(t(SUC n)) <= m(s)))`,
  ("@binding:Logic/lpo.ml:71:4:WF_MINIMAL_DCHAIN:0", {miz|parameter R be A->A->bool;
!(m:A->num).
    (WF:(A->A->bool)->bool) (R:A->A->bool) =
    ~(?(t:num->A).
          (!(n:num).
               (R:A->A->bool) ((t:num->A) ((SUC:num->num) (n:num)))
               ((t:num->A) (n:num))) /\
          (!(s:A).
               (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A)
               ==> (m:A->num) ((t:num->A) 0) <= (m:A->num) (s:A)) /\
          (!(n:num) (s:A).
               (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
               (R:A->A->bool) (s:A) ((t:num->A) (n:num))
               ==> (m:A->num) ((t:num->A) ((SUC:num->num) (n:num))) <=
                   (m:A->num) (s:A))) [1]
proof
  let m be A->num;
  (?(s:num->A).
       !(n:num).
           (R:A->A->bool) ((s:num->A) ((SUC:num->num) (n:num)))
           ((s:num->A) (n:num)))
  ==> (?(t:num->A).
           (!(n:num).
                (R:A->A->bool) ((t:num->A) ((SUC:num->num) (n:num)))
                ((t:num->A) (n:num))) /\
           (!(s:A).
                (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A)
                ==> (m:A->num) ((t:num->A) 0) <= (m:A->num) (s:A)) /\
           (!(n:num) (s:A).
                (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
                (R:A->A->bool) (s:A) ((t:num->A) (n:num))
                ==> (m:A->num) ((t:num->A) ((SUC:num->num) (n:num))) <=
                    (m:A->num) (s:A))) [2]
  proof
    assume ?(s:num->A).
               !(n:num).
                   (R:A->A->bool) ((s:num->A) ((SUC:num->num) (n:num)))
                   ((s:num->A) (n:num)) [3];
    ?(n:num) (s:A).
        (?(s':num->A).
             (s':num->A) 0 = (s:A) /\
             (!(n:num).
                  (R:A->A->bool) ((s':num->A) ((SUC:num->num) (n:num)))
                  ((s':num->A) (n:num)))) /\
        (m:A->num) (s:A) = (n:num) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),3;
    ?(n:num).
        (\(n:num).
             ?(s:A).
                 (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
                 (m:A->num) (s:A) = (n:num))
        (n:num) [5]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [NONWF])),3,4;
    !(n_0:num).
        (\(n:num).
             ?(s:A).
                 (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
                 (m:A->num) (s:A) = (n:num))
        (n_0:num) /\
        (!(m':num).
             (m':num) < (n_0:num)
             ==> ~(\(n:num).
                       ?(s:A).
                           (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                           (s:A) /\
                           (m:A->num) (s:A) = (n:num))
                  (m':num))
        ==> (?(t:num->A).
                 (!(n:num).
                      (R:A->A->bool)
                      ((t:num->A) ((SUC:num->num) (n:num)))
                      ((t:num->A) (n:num))) /\
                 (!(s:A).
                      (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                      (s:A)
                      ==> (m:A->num) ((t:num->A) 0) <= (m:A->num) (s:A)) /\
                 (!(n:num) (s:A).
                      (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                      (s:A) /\
                      (R:A->A->bool) (s:A) ((t:num->A) (n:num))
                      ==> (m:A->num)
                          ((t:num->A) ((SUC:num->num) (n:num))) <=
                          (m:A->num) (s:A))) [6]
    proof
      let n_0 be num;
      !(a:A).
          (!(m':num).
               (m':num) < (n_0:num)
               ==> ~(?(s:A).
                         (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                         (s:A) /\
                         (m:A->num) (s:A) = (m':num)))
          ==> (m:A->num) (a:A) = (n_0:num)
          ==> (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (a:A)
          ==> (?(t:num->A).
                   (!(n:num).
                        (R:A->A->bool)
                        ((t:num->A) ((SUC:num->num) (n:num)))
                        ((t:num->A) (n:num))) /\
                   (!(s:A).
                        (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                        (s:A)
                        ==> (m:A->num) ((t:num->A) 0) <=
                            (m:A->num) (s:A)) /\
                   (!(n:num) (s:A).
                        (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                        (s:A) /\
                        (R:A->A->bool) (s:A) ((t:num->A) (n:num))
                        ==> (m:A->num)
                            ((t:num->A) ((SUC:num->num) (n:num))) <=
                            (m:A->num) (s:A))) [7]
      proof
        let a be A;
        assume !(m':num).
                   (m':num) < (n_0:num)
                   ==> ~(?(s:A).
                             (NONWF:(A->A->bool)->A->bool)
                             (R:A->A->bool)
                             (s:A) /\
                             (m:A->num) (s:A) = (m':num)) [8];
        assume (m:A->num) (a:A) = (n_0:num) [9];
        assume (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (a:A) [10];
        !(s:A).
            (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A)
            ==> (m:A->num) (a:A) <= (m:A->num) (s:A) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [NOT_LT]),3,10,9,8;
        (!(s:A).
             (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A)
             ==> (m:A->num) (a:A) <= (m:A->num) (s:A))
        ==> (?(t:num->A).
                 (!(n:num).
                      (R:A->A->bool)
                      ((t:num->A) ((SUC:num->num) (n:num)))
                      ((t:num->A) (n:num))) /\
                 (!(s:A).
                      (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                      (s:A)
                      ==> (m:A->num) ((t:num->A) 0) <= (m:A->num) (s:A)) /\
                 (!(n:num) (s:A).
                      (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                      (s:A) /\
                      (R:A->A->bool) (s:A) ((t:num->A) (n:num))
                      ==> (m:A->num)
                          ((t:num->A) ((SUC:num->num) (n:num))) <=
                          (m:A->num) (s:A))) [12]
        proof
          assume !(s:A).
                     (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A)
                     ==> (m:A->num) (a:A) <= (m:A->num) (s:A) [13];
          !(t:num->A).
              (t:num->A) 0 = (a:A) /\
              (!(n:num).
                   (t:num->A) ((SUC:num->num) (n:num)) =
                   (\(b:A) (n:num).
                        @(c:A).
                            (NONWF:(A->A->bool)->A->bool)
                            (R:A->A->bool)
                            (c:A) /\
                            (R:A->A->bool) (c:A) (b:A) /\
                            (!(d:A).
                                 (NONWF:(A->A->bool)->A->bool)
                                 (R:A->A->bool)
                                 (d:A) /\
                                 (R:A->A->bool) (d:A) (b:A)
                                 ==> (m:A->num) (c:A) <=
                                     (m:A->num) (d:A)))
                   ((t:num->A) (n:num))
                   (n:num))
              ==> (!(n:num).
                       (R:A->A->bool)
                       ((t:num->A) ((SUC:num->num) (n:num)))
                       ((t:num->A) (n:num))) /\
                  (!(s:A).
                       (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                       (s:A)
                       ==> (m:A->num) ((t:num->A) 0) <=
                           (m:A->num) (s:A)) /\
                  (!(n:num) (s:A).
                       (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                       (s:A) /\
                       (R:A->A->bool) (s:A) ((t:num->A) (n:num))
                       ==> (m:A->num)
                           ((t:num->A) ((SUC:num->num) (n:num))) <=
                           (m:A->num) (s:A)) [14]
          proof
            let t be num->A;
            (!(n:num).
                 (t:num->A) ((SUC:num->num) (n:num)) =
                 (@(c:A).
                      (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                      (c:A) /\
                      (R:A->A->bool) (c:A) ((t:num->A) (n:num)) /\
                      (!(d:A).
                           (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                           (d:A) /\
                           (R:A->A->bool) (d:A) ((t:num->A) (n:num))
                           ==> (m:A->num) (c:A) <= (m:A->num) (d:A))))
            ==> (t:num->A) 0 = (a:A)
            ==> (!(n:num).
                     (R:A->A->bool)
                     ((t:num->A) ((SUC:num->num) (n:num)))
                     ((t:num->A) (n:num))) /\
                (!(s:A).
                     (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A)
                     ==> (m:A->num) ((t:num->A) 0) <= (m:A->num) (s:A)) /\
                (!(n:num) (s:A).
                     (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
                     (R:A->A->bool) (s:A) ((t:num->A) (n:num))
                     ==> (m:A->num)
                         ((t:num->A) ((SUC:num->num) (n:num))) <=
                         (m:A->num) (s:A)) [15]
            proof
              assume !(n:num).
                         (t:num->A) ((SUC:num->num) (n:num)) =
                         (@(c:A).
                              (NONWF:(A->A->bool)->A->bool)
                              (R:A->A->bool)
                              (c:A) /\
                              (R:A->A->bool) (c:A) ((t:num->A) (n:num)) /\
                              (!(d:A).
                                   (NONWF:(A->A->bool)->A->bool)
                                   (R:A->A->bool)
                                   (d:A) /\
                                   (R:A->A->bool) (d:A)
                                   ((t:num->A) (n:num))
                                   ==> (m:A->num) (c:A) <=
                                       (m:A->num) (d:A))) [16];
              assume (t:num->A) 0 = (a:A) [17];
              !(s:A).
                  (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A)
                  ==> (m:A->num) ((t:num->A) 0) <= (m:A->num) (s:A) [18]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,10,9,8,13,17,16;
              (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
              ((t:num->A) 0) [19]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,10,9,8,13,17,16;
              ?(c:A).
                  (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (c:A) /\
                  (R:A->A->bool) (c:A) ((t:num->A) 0) /\
                  (!(d:A).
                       (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                       (d:A) /\
                       (R:A->A->bool) (d:A) ((t:num->A) 0)
                       ==> (m:A->num) (c:A) <= (m:A->num) (d:A)) [20]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC WF_MINIMAL_STEP),3,10,9,8,13,17,16,19;
              (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
              (@(c:A).
                   (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (c:A) /\
                   (R:A->A->bool) (c:A) ((t:num->A) 0) /\
                   (!(d:A).
                        (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                        (d:A) /\
                        (R:A->A->bool) (d:A) ((t:num->A) 0)
                        ==> (m:A->num) (c:A) <= (m:A->num) (d:A))) /\
              (R:A->A->bool)
              (@(c:A).
                   (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (c:A) /\
                   (R:A->A->bool) (c:A) ((t:num->A) 0) /\
                   (!(d:A).
                        (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                        (d:A) /\
                        (R:A->A->bool) (d:A) ((t:num->A) 0)
                        ==> (m:A->num) (c:A) <= (m:A->num) (d:A)))
              ((t:num->A) 0) /\
              (!(s:A).
                   (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
                   (R:A->A->bool) (s:A) ((t:num->A) 0)
                   ==> (m:A->num)
                       (@(c:A).
                            (NONWF:(A->A->bool)->A->bool)
                            (R:A->A->bool)
                            (c:A) /\
                            (R:A->A->bool) (c:A) ((t:num->A) 0) /\
                            (!(d:A).
                                 (NONWF:(A->A->bool)->A->bool)
                                 (R:A->A->bool)
                                 (d:A) /\
                                 (R:A->A->bool) (d:A) ((t:num->A) 0)
                                 ==> (m:A->num) (c:A) <=
                                     (m:A->num) (d:A))) <=
                       (m:A->num) (s:A)) [21]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),3,10,9,8,13,17,16,20;
              (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
              ((t:num->A) ((SUC:num->num) 0)) /\
              (R:A->A->bool) ((t:num->A) ((SUC:num->num) 0))
              ((t:num->A) 0) /\
              (!(s:A).
                   (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
                   (R:A->A->bool) (s:A) ((t:num->A) 0)
                   ==> (m:A->num) ((t:num->A) ((SUC:num->num) 0)) <=
                       (m:A->num) (s:A)) [22]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) SUBST1_TAC (SPEC (parse_term "0")))),3,10,9,8,13,17,16,21;
              !(n:num).
                  (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                  ((t:num->A) ((SUC:num->num) (n:num))) /\
                  (R:A->A->bool) ((t:num->A) ((SUC:num->num) (n:num)))
                  ((t:num->A) (n:num)) /\
                  (!(s:A).
                       (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                       (s:A) /\
                       (R:A->A->bool) (s:A) ((t:num->A) (n:num))
                       ==> (m:A->num)
                           ((t:num->A) ((SUC:num->num) (n:num))) <=
                           (m:A->num) (s:A))
                  ==> (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                      ((t:num->A)
                      ((SUC:num->num) ((SUC:num->num) (n:num)))) /\
                      (R:A->A->bool)
                      ((t:num->A)
                      ((SUC:num->num) ((SUC:num->num) (n:num))))
                      ((t:num->A) ((SUC:num->num) (n:num))) /\
                      (!(s:A).
                           (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                           (s:A) /\
                           (R:A->A->bool) (s:A)
                           ((t:num->A) ((SUC:num->num) (n:num)))
                           ==> (m:A->num)
                               ((t:num->A)
                               ((SUC:num->num)
                               ((SUC:num->num) (n:num)))) <=
                               (m:A->num) (s:A)) [23]
              proof
                let n be num;
                assume (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                       ((t:num->A) ((SUC:num->num) (n:num))) /\
                       (R:A->A->bool)
                       ((t:num->A) ((SUC:num->num) (n:num)))
                       ((t:num->A) (n:num)) /\
                       (!(s:A).
                            (NONWF:(A->A->bool)->A->bool)
                            (R:A->A->bool)
                            (s:A) /\
                            (R:A->A->bool) (s:A) ((t:num->A) (n:num))
                            ==> (m:A->num)
                                ((t:num->A) ((SUC:num->num) (n:num))) <=
                                (m:A->num) (s:A)) [24];
                (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                ((t:num->A) ((SUC:num->num) (n:num))) [25]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,10,9,8,13,17,16,24;
                ?(c:A).
                    (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (c:A) /\
                    (R:A->A->bool) (c:A)
                    ((t:num->A) ((SUC:num->num) (n:num))) /\
                    (!(d:A).
                         (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                         (d:A) /\
                         (R:A->A->bool) (d:A)
                         ((t:num->A) ((SUC:num->num) (n:num)))
                         ==> (m:A->num) (c:A) <= (m:A->num) (d:A)) [26]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC WF_MINIMAL_STEP),3,10,9,8,13,17,16,24,25;
                (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                (@(c:A).
                     (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (c:A) /\
                     (R:A->A->bool) (c:A)
                     ((t:num->A) ((SUC:num->num) (n:num))) /\
                     (!(d:A).
                          (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                          (d:A) /\
                          (R:A->A->bool) (d:A)
                          ((t:num->A) ((SUC:num->num) (n:num)))
                          ==> (m:A->num) (c:A) <= (m:A->num) (d:A))) /\
                (R:A->A->bool)
                (@(c:A).
                     (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (c:A) /\
                     (R:A->A->bool) (c:A)
                     ((t:num->A) ((SUC:num->num) (n:num))) /\
                     (!(d:A).
                          (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                          (d:A) /\
                          (R:A->A->bool) (d:A)
                          ((t:num->A) ((SUC:num->num) (n:num)))
                          ==> (m:A->num) (c:A) <= (m:A->num) (d:A)))
                ((t:num->A) ((SUC:num->num) (n:num))) /\
                (!(s:A).
                     (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
                     (R:A->A->bool) (s:A)
                     ((t:num->A) ((SUC:num->num) (n:num)))
                     ==> (m:A->num)
                         (@(c:A).
                              (NONWF:(A->A->bool)->A->bool)
                              (R:A->A->bool)
                              (c:A) /\
                              (R:A->A->bool) (c:A)
                              ((t:num->A) ((SUC:num->num) (n:num))) /\
                              (!(d:A).
                                   (NONWF:(A->A->bool)->A->bool)
                                   (R:A->A->bool)
                                   (d:A) /\
                                   (R:A->A->bool) (d:A)
                                   ((t:num->A)
                                   ((SUC:num->num) (n:num)))
                                   ==> (m:A->num) (c:A) <=
                                       (m:A->num) (d:A))) <=
                         (m:A->num) (s:A)) [27]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (CONV_TAC SELECT_CONV),3,10,9,8,13,17,16,24,26;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) SUBST1_TAC (SPEC (parse_term "SUC n")))),3,10,9,8,13,17,16,24,27;
              !(n:num).
                  (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                  ((t:num->A) ((SUC:num->num) (n:num))) /\
                  (R:A->A->bool) ((t:num->A) ((SUC:num->num) (n:num)))
                  ((t:num->A) (n:num)) /\
                  (!(s:A).
                       (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                       (s:A) /\
                       (R:A->A->bool) (s:A) ((t:num->A) (n:num))
                       ==> (m:A->num)
                           ((t:num->A) ((SUC:num->num) (n:num))) <=
                           (m:A->num) (s:A)) [28]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),3,10,9,8,13,17,16,22,23;
              (!(n:num).
                   (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                   ((t:num->A) ((SUC:num->num) (n:num)))) /\
              (!(n:num).
                   (R:A->A->bool) ((t:num->A) ((SUC:num->num) (n:num)))
                   ((t:num->A) (n:num))) /\
              (!(n:num) (s:A).
                   (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
                   (R:A->A->bool) (s:A) ((t:num->A) (n:num))
                   ==> (m:A->num) ((t:num->A) ((SUC:num->num) (n:num))) <=
                       (m:A->num) (s:A)) [29]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [AND_FORALL_THM]),3,10,9,8,13,17,16,28;
              (!(s:A).
                   (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A)
                   ==> (m:A->num) ((t:num->A) 0) <= (m:A->num) (s:A)) /\
              (!(n:num).
                   (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                   ((t:num->A) ((SUC:num->num) (n:num)))) /\
              (!(n:num).
                   (R:A->A->bool) ((t:num->A) ((SUC:num->num) (n:num)))
                   ((t:num->A) (n:num))) /\
              (!(n:num) (s:A).
                   (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
                   (R:A->A->bool) (s:A) ((t:num->A) (n:num))
                   ==> (m:A->num) ((t:num->A) ((SUC:num->num) (n:num))) <=
                       (m:A->num) (s:A)) [30]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,10,9,8,13,17,16,18,29;
              ?(d:bool).
                  (!(s:A).
                       (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                       (s:A)
                       ==> (m:A->num) ((t:num->A) 0) <=
                           (m:A->num) (s:A)) /\
                  (d:bool) /\
                  (!(n:num).
                       (R:A->A->bool)
                       ((t:num->A) ((SUC:num->num) (n:num)))
                       ((t:num->A) (n:num))) /\
                  (!(n:num) (s:A).
                       (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                       (s:A) /\
                       (R:A->A->bool) (s:A) ((t:num->A) (n:num))
                       ==> (m:A->num)
                           ((t:num->A) ((SUC:num->num) (n:num))) <=
                           (m:A->num) (s:A)) [31]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(!n. NONWF R (t(SUC n):A))")),3,10,9,8,13,17,16,30;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "!d. b /\\ d /\\ a /\\ c ==> a /\\ b /\\ c"))),3,10,9,8,13,17,16,31;
            (t:num->A) 0 = (a:A) /\
            (!(n:num).
                 (t:num->A) ((SUC:num->num) (n:num)) =
                 (@(c:A).
                      (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                      (c:A) /\
                      (R:A->A->bool) (c:A) ((t:num->A) (n:num)) /\
                      (!(d:A).
                           (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                           (d:A) /\
                           (R:A->A->bool) (d:A) ((t:num->A) (n:num))
                           ==> (m:A->num) (c:A) <= (m:A->num) (d:A))))
            ==> (!(n:num).
                     (R:A->A->bool)
                     ((t:num->A) ((SUC:num->num) (n:num)))
                     ((t:num->A) (n:num))) /\
                (!(s:A).
                     (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A)
                     ==> (m:A->num) ((t:num->A) 0) <= (m:A->num) (s:A)) /\
                (!(n:num) (s:A).
                     (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
                     (R:A->A->bool) (s:A) ((t:num->A) (n:num))
                     ==> (m:A->num)
                         ((t:num->A) ((SUC:num->num) (n:num))) <=
                         (m:A->num) (s:A)) [32]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),3,10,9,8,13,15;
          qed
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [])),3,10,9,8,13,32;
          !(fn:num->A).
              (fn:num->A) 0 = (a:A) /\
              (!(n:num).
                   (fn:num->A) ((SUC:num->num) (n:num)) =
                   (\(b:A) (n:num).
                        @(c:A).
                            (NONWF:(A->A->bool)->A->bool)
                            (R:A->A->bool)
                            (c:A) /\
                            (R:A->A->bool) (c:A) (b:A) /\
                            (!(d:A).
                                 (NONWF:(A->A->bool)->A->bool)
                                 (R:A->A->bool)
                                 (d:A) /\
                                 (R:A->A->bool) (d:A) (b:A)
                                 ==> (m:A->num) (c:A) <=
                                     (m:A->num) (d:A)))
                   ((fn:num->A) (n:num))
                   (n:num))
              ==> (!(n:num).
                       (R:A->A->bool)
                       ((fn:num->A) ((SUC:num->num) (n:num)))
                       ((fn:num->A) (n:num))) /\
                  (!(s:A).
                       (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                       (s:A)
                       ==> (m:A->num) ((fn:num->A) 0) <=
                           (m:A->num) (s:A)) /\
                  (!(n:num) (s:A).
                       (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                       (s:A) /\
                       (R:A->A->bool) (s:A) ((fn:num->A) (n:num))
                       ==> (m:A->num)
                           ((fn:num->A) ((SUC:num->num) (n:num))) <=
                           (m:A->num) (s:A)) [33]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "t:num->A"))),3,10,9,8,13,14;
          (?(fn:num->A).
               (fn:num->A) 0 = (a:A) /\
               (!(n:num).
                    (fn:num->A) ((SUC:num->num) (n:num)) =
                    (\(b:A) (n:num).
                         @(c:A).
                             (NONWF:(A->A->bool)->A->bool)
                             (R:A->A->bool)
                             (c:A) /\
                             (R:A->A->bool) (c:A) (b:A) /\
                             (!(d:A).
                                  (NONWF:(A->A->bool)->A->bool)
                                  (R:A->A->bool)
                                  (d:A) /\
                                  (R:A->A->bool) (d:A) (b:A)
                                  ==> (m:A->num) (c:A) <=
                                      (m:A->num) (d:A)))
                    ((fn:num->A) (n:num))
                    (n:num)))
          ==> (?(t:num->A).
                   (!(n:num).
                        (R:A->A->bool)
                        ((t:num->A) ((SUC:num->num) (n:num)))
                        ((t:num->A) (n:num))) /\
                   (!(s:A).
                        (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                        (s:A)
                        ==> (m:A->num) ((t:num->A) 0) <=
                            (m:A->num) (s:A)) /\
                   (!(n:num) (s:A).
                        (NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                        (s:A) /\
                        (R:A->A->bool) (s:A) ((t:num->A) (n:num))
                        ==> (m:A->num)
                            ((t:num->A) ((SUC:num->num) (n:num))) <=
                            (m:A->num) (s:A))) [34]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS)),3,10,9,8,13,33;
          ?(t:num->A).
              (!(n:num).
                   (R:A->A->bool) ((t:num->A) ((SUC:num->num) (n:num)))
                   ((t:num->A) (n:num))) /\
              (!(s:A).
                   (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A)
                   ==> (m:A->num) ((t:num->A) 0) <= (m:A->num) (s:A)) /\
              (!(n:num) (s:A).
                   (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
                   (R:A->A->bool) (s:A) ((t:num->A) (n:num))
                   ==> (m:A->num) ((t:num->A) ((SUC:num->num) (n:num))) <=
                       (m:A->num) (s:A)) [35] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term "a:A";
     parse_term
       "\\b (n:num). @c. NONWF(R) c /\\ R c b /\\\n                            !d. NONWF(R) d /\\ R d b ==> (m:A->num)(c) <= m(d)"]
     num_RECURSION)),3,10,9,8,13,34;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),3,10,9,8,13,35;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!s. NONWF R s ==> (m:A->num)(a) <= m(s)")
  ASSUME_TAC),3,10,9,8,11,12;
      (?(s:A).
           (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
           (m:A->num) (s:A) = (n_0:num)) /\
      (!(m':num).
           (m':num) < (n_0:num)
           ==> ~(?(s:A).
                     (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
                     (m:A->num) (s:A) = (m':num)))
      ==> (?(t:num->A).
               (!(n:num).
                    (R:A->A->bool)
                    ((t:num->A) ((SUC:num->num) (n:num)))
                    ((t:num->A) (n:num))) /\
               (!(s:A).
                    (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A)
                    ==> (m:A->num) ((t:num->A) 0) <= (m:A->num) (s:A)) /\
               (!(n:num) (s:A).
                    (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
                    (R:A->A->bool) (s:A) ((t:num->A) (n:num))
                    ==> (m:A->num)
                        ((t:num->A) ((SUC:num->num) (n:num))) <=
                        (m:A->num) (s:A))) [36] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (CONJUNCTS_THEN2 (X_CHOOSE_THEN (parse_term "a:A") STRIP_ASSUME_TAC)
     ASSUME_TAC)),3,7;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [])),3,36;
    (?(n:num).
         (\(n:num).
              ?(s:A).
                  (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
                  (m:A->num) (s:A) = (n:num))
         (n:num) /\
         (!(m':num).
              (m':num) < (n:num)
              ==> ~(\(n:num).
                        ?(s:A).
                            (NONWF:(A->A->bool)->A->bool)
                            (R:A->A->bool)
                            (s:A) /\
                            (m:A->num) (s:A) = (n:num))
                   (m':num)))
    ==> (?(t:num->A).
             (!(n:num).
                  (R:A->A->bool) ((t:num->A) ((SUC:num->num) (n:num)))
                  ((t:num->A) (n:num))) /\
             (!(s:A).
                  (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A)
                  ==> (m:A->num) ((t:num->A) 0) <= (m:A->num) (s:A)) /\
             (!(n:num) (s:A).
                  (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
                  (R:A->A->bool) (s:A) ((t:num->A) (n:num))
                  ==> (m:A->num) ((t:num->A) ((SUC:num->num) (n:num))) <=
                      (m:A->num) (s:A))) [37]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "n_0:num") MP_TAC))),3,6;
    (?(n:num).
         (\(n:num).
              ?(s:A).
                  (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
                  (m:A->num) (s:A) = (n:num))
         (n:num)) /\
    ((?(n:num).
          (\(n:num).
               ?(s:A).
                   (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
                   (m:A->num) (s:A) = (n:num))
          (n:num) /\
          (!(m':num).
               (m':num) < (n:num)
               ==> ~(\(n:num).
                         ?(s:A).
                             (NONWF:(A->A->bool)->A->bool)
                             (R:A->A->bool)
                             (s:A) /\
                             (m:A->num) (s:A) = (n:num))
                    (m':num)))
     ==> (?(t:num->A).
              (!(n:num).
                   (R:A->A->bool) ((t:num->A) ((SUC:num->num) (n:num)))
                   ((t:num->A) (n:num))) /\
              (!(s:A).
                   (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A)
                   ==> (m:A->num) ((t:num->A) 0) <= (m:A->num) (s:A)) /\
              (!(n:num) (s:A).
                   (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
                   (R:A->A->bool) (s:A) ((t:num->A) (n:num))
                   ==> (m:A->num) ((t:num->A) ((SUC:num->num) (n:num))) <=
                       (m:A->num) (s:A)))) [38]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC)),3,5,37;
    (?(n:num).
         (\(n:num).
              ?(s:A).
                  (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
                  (m:A->num) (s:A) = (n:num))
         (n:num)) =
    (?(n:num).
         (\(n:num).
              ?(s:A).
                  (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
                  (m:A->num) (s:A) = (n:num))
         (n:num) /\
         (!(m':num).
              (m':num) < (n:num)
              ==> ~(\(n:num).
                        ?(s:A).
                            (NONWF:(A->A->bool)->A->bool)
                            (R:A->A->bool)
                            (s:A) /\
                            (m:A->num) (s:A) = (n:num))
                   (m':num)))
    ==> (?(t:num->A).
             (!(n:num).
                  (R:A->A->bool) ((t:num->A) ((SUC:num->num) (n:num)))
                  ((t:num->A) (n:num))) /\
             (!(s:A).
                  (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A)
                  ==> (m:A->num) ((t:num->A) 0) <= (m:A->num) (s:A)) /\
             (!(n:num) (s:A).
                  (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
                  (R:A->A->bool) (s:A) ((t:num->A) (n:num))
                  ==> (m:A->num) ((t:num->A) ((SUC:num->num) (n:num))) <=
                      (m:A->num) (s:A))) [39]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (TAUT (parse_term "a /\\ (b ==> c) ==> (a <=> b) ==> c")))),3,38;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (SPEC (parse_term "\\n. ?s. NONWF(R) s /\\ ((m:A->num)(s) = n)") num_WOP)),3,39;
  (?(t:num->A).
       (!(n:num).
            (R:A->A->bool) ((t:num->A) ((SUC:num->num) (n:num)))
            ((t:num->A) (n:num))) /\
       (!(s:A).
            (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A)
            ==> (m:A->num) ((t:num->A) 0) <= (m:A->num) (s:A)) /\
       (!(n:num) (s:A).
            (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
            (R:A->A->bool) (s:A) ((t:num->A) (n:num))
            ==> (m:A->num) ((t:num->A) ((SUC:num->num) (n:num))) <=
                (m:A->num) (s:A)))
  ==> (?(s:num->A).
           !(n:num).
               (R:A->A->bool) ((s:num->A) ((SUC:num->num) (n:num)))
               ((s:num->A) (n:num))) [40] from MESON_TAC [];
  (?(s:num->A).
       !(n:num).
           (R:A->A->bool) ((s:num->A) ((SUC:num->num) (n:num)))
           ((s:num->A) (n:num))) =
  (?(t:num->A).
       (!(n:num).
            (R:A->A->bool) ((t:num->A) ((SUC:num->num) (n:num)))
            ((t:num->A) (n:num))) /\
       (!(s:A).
            (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A)
            ==> (m:A->num) ((t:num->A) 0) <= (m:A->num) (s:A)) /\
       (!(n:num) (s:A).
            (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
            (R:A->A->bool) (s:A) ((t:num->A) (n:num))
            ==> (m:A->num) ((t:num->A) ((SUC:num->num) (n:num))) <=
                (m:A->num) (s:A))) [41]
    by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),2,40;
  ~(?(s:num->A).
        !(n:num).
            (R:A->A->bool) ((s:num->A) ((SUC:num->num) (n:num)))
            ((s:num->A) (n:num))) =
  ~(?(t:num->A).
        (!(n:num).
             (R:A->A->bool) ((t:num->A) ((SUC:num->num) (n:num)))
             ((t:num->A) (n:num))) /\
        (!(s:A).
             (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A)
             ==> (m:A->num) ((t:num->A) 0) <= (m:A->num) (s:A)) /\
        (!(n:num) (s:A).
             (NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (s:A) /\
             (R:A->A->bool) (s:A) ((t:num->A) (n:num))
             ==> (m:A->num) ((t:num->A) ((SUC:num->num) (n:num))) <=
                 (m:A->num) (s:A))) [42]
    by MIZ3_HOL_BRANCHES [] 1 (AP_TERM_TAC),41;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WF_DCHAIN]),42;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Simple subsequence lemma finitely partitioning an infinite sequence.      *)
(* ------------------------------------------------------------------------- *)

let SEQUENCE_SUBSEQUENCE = Miz3_inline.prove
 (`!P (x:num->A).
        (!n. ?m. n < m /\ P(x m)) ==> ?f. subseq f /\ !n. P(x(f n))`,
  ("@binding:Logic/lpo.ml:105:4:SEQUENCE_SUBSEQUENCE:0", {miz|!(P:A->bool) (x:num->A).
    (!(n:num).
         ?(m:num).
             (n:num) < (m:num) /\ (P:A->bool) ((x:num->A) (m:num)))
    ==> (?(f:num->num).
             (subseq:(num->num)->bool) (f:num->num) /\
             (!(n:num).
                  (P:A->bool) ((x:num->A) ((f:num->num) (n:num))))) [1]
proof
  let P be A->bool;
  let x be num->A;
  !(st:num->num).
      (!(n:num). (P:A->bool) ((x:num->A) ((st:num->num) (n:num))))
      ==> (!(n:num). (n:num) < (st:num->num) (n:num))
      ==> (?(f:num->num).
               (subseq:(num->num)->bool) (f:num->num) /\
               (!(n:num).
                    (P:A->bool) ((x:num->A) ((f:num->num) (n:num))))) [2]
  proof
    let st be num->num;
    assume !(n:num). (P:A->bool) ((x:num->A) ((st:num->num) (n:num))) [3];
    assume !(n:num). (n:num) < (st:num->num) (n:num) [4];
    !(s:num->num).
        (s:num->num) 0 = (st:num->num) 0 /\
        (!(n:num).
             (s:num->num) ((SUC:num->num) (n:num)) =
             (\(m:num) (p:num). (st:num->num) (m:num))
             ((s:num->num) (n:num))
             (n:num))
        ==> (subseq:(num->num)->bool) (s:num->num) /\
            (!(n:num). (P:A->bool) ((x:num->A) ((s:num->num) (n:num)))) [5]
    proof
      let s be num->num;
      (!(n:num).
           (s:num->num) ((SUC:num->num) (n:num)) =
           (st:num->num) ((s:num->num) (n:num)))
      ==> (s:num->num) 0 = (st:num->num) 0
      ==> (subseq:(num->num)->bool) (s:num->num) /\
          (!(n:num). (P:A->bool) ((x:num->A) ((s:num->num) (n:num)))) [6]
      proof
        assume !(n:num).
                   (s:num->num) ((SUC:num->num) (n:num)) =
                   (st:num->num) ((s:num->num) (n:num)) [7];
        assume (s:num->num) 0 = (st:num->num) 0 [8];
        !(n:num).
            (s:num->num) (n:num) <
            (s:num->num) ((SUC:num->num) (n:num)) [9]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),4,3,8,7;
        (subseq:(num->num)->bool) (s:num->num) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [SUBSEQ_SUC]),4,3,8,7,9;
        (P:A->bool) ((x:num->A) ((s:num->num) 0)) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),4,3,8,7;
        !(n:num).
            (P:A->bool) ((x:num->A) ((s:num->num) (n:num)))
            ==> (P:A->bool)
                ((x:num->A) ((s:num->num) ((SUC:num->num) (n:num)))) [12]
        proof
          let n be num;
          assume (P:A->bool) ((x:num->A) ((s:num->num) (n:num))) [13];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,3,8,7,13;
        !(n:num). (P:A->bool) ((x:num->A) ((s:num->num) (n:num))) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (INDUCT_TAC),4,3,8,7,11,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),4,3,8,7,10,14;
      (s:num->num) 0 = (st:num->num) 0 /\
      (!(n:num).
           (s:num->num) ((SUC:num->num) (n:num)) =
           (st:num->num) ((s:num->num) (n:num)))
      ==> (subseq:(num->num)->bool) (s:num->num) /\
          (!(n:num). (P:A->bool) ((x:num->A) ((s:num->num) (n:num)))) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),4,3,6;
    qed
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [])),4,3,15;
    !(fn:num->num).
        (fn:num->num) 0 = (st:num->num) 0 /\
        (!(n:num).
             (fn:num->num) ((SUC:num->num) (n:num)) =
             (\(m:num) (p:num). (st:num->num) (m:num))
             ((fn:num->num) (n:num))
             (n:num))
        ==> (subseq:(num->num)->bool) (fn:num->num) /\
            (!(n:num).
                 (P:A->bool) ((x:num->A) ((fn:num->num) (n:num)))) [16]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "s:num->num"))),4,3,5;
    (?(fn:num->num).
         (fn:num->num) 0 = (st:num->num) 0 /\
         (!(n:num).
              (fn:num->num) ((SUC:num->num) (n:num)) =
              (\(m:num) (p:num). (st:num->num) (m:num))
              ((fn:num->num) (n:num))
              (n:num)))
    ==> (?(f:num->num).
             (subseq:(num->num)->bool) (f:num->num) /\
             (!(n:num).
                  (P:A->bool) ((x:num->A) ((f:num->num) (n:num))))) [17]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC MONO_EXISTS)),4,3,16;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC
  (ISPECL [parse_term "st(0):num"; parse_term "\\m:num p:num. st(m):num"]
     num_RECURSION)),4,3,17;
  (?(m:num->num).
       (!(n:num). (n:num) < (m:num->num) (n:num)) /\
       (!(n:num). (P:A->bool) ((x:num->A) ((m:num->num) (n:num)))))
  ==> (?(f:num->num).
           (subseq:(num->num)->bool) (f:num->num) /\
           (!(n:num). (P:A->bool) ((x:num->A) ((f:num->num) (n:num))))) [18]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "st:num->num") STRIP_ASSUME_TAC)),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SKOLEM_THM; FORALL_AND_THM]),18;
|miz}));;

let SEQUENCE_PARTITION_LEMMA = Miz3_inline.prove
 (`!x:num->A s. FINITE(s) /\ (!n. x(n) IN s)
                ==> ?a f. subseq f /\ (!n. x(f n) = a)`,
  ("@binding:Logic/lpo.ml:116:4:SEQUENCE_PARTITION_LEMMA:0", {miz|!(x:num->A) (s:A->bool).
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(n:num). (x:num->A) (n:num) IN (s:A->bool))
    ==> (?(a:A) (f:num->num).
             (subseq:(num->num)->bool) (f:num->num) /\
             (!(n:num). (x:num->A) ((f:num->num) (n:num)) = (a:A))) [1]
proof
  !(s:A->bool) (x:num->A).
      (FINITE:(A->bool)->bool) (s:A->bool) /\
      (!(n:num). (x:num->A) (n:num) IN (s:A->bool))
      ==> (?(a:A) (f:num->num).
               (subseq:(num->num)->bool) (f:num->num) /\
               (!(n:num). (x:num->A) ((f:num->num) (n:num)) = (a:A))) [2]
  proof
    let s be A->bool;
    let x be num->A;
    (FINITE:(A->bool)->bool) (s:A->bool) /\
    (!(n:num). (x:num->A) (n:num) IN (s:A->bool))
    ==> (?(a:A) (f:num->num).
             (subseq:(num->num)->bool) (f:num->num) /\
             (!(n:num). (x:num->A) ((f:num->num) (n:num)) = (a:A))) [3]
    proof
      assume (FINITE:(A->bool)->bool) (s:A->bool) /\
             (!(n:num). (x:num->A) (n:num) IN (s:A->bool)) [4];
      (?(n:num). !(m:num). ~((n:num) < (m:num)))
      ==> (?(a:A).
               !(n:num).
                   ?(m:num).
                       (n:num) < (m:num) /\ (x:num->A) (m:num) = (a:A)) [5]
        from MESON_TAC [LT];
      !(b:A) (s:A->bool).
          ((?(n:num).
                !(m:num).
                    (n:num) < (m:num)
                    ==> (x:num->A) (m:num) IN (s:A->bool))
           ==> (?(a:A).
                    !(n:num).
                        ?(m:num).
                            (n:num) < (m:num) /\
                            (x:num->A) (m:num) = (a:A)))
          ==> (?(n:num).
                   !(m:num).
                       (n:num) < (m:num)
                       ==> (x:num->A) (m:num) IN
                           (b:A) INSERT (s:A->bool))
          ==> (?(a:A).
                   !(n:num).
                       ?(m:num).
                           (n:num) < (m:num) /\
                           (x:num->A) (m:num) = (a:A)) [6]
      proof
        let b be A;
        let s be A->bool;
        (!(n:num).
             ?(m:num).
                 (n:num) < (m:num) /\
                 ~((x:num->A) (m:num) IN (s:A->bool))) /\
        (?(n:num).
             !(m:num).
                 (n:num) < (m:num)
                 ==> (x:num->A) (m:num) = (b:A) \/
                     (x:num->A) (m:num) IN (s:A->bool))
        ==> (?(a:A).
                 !(n:num).
                     ?(m:num).
                         (n:num) < (m:num) /\
                         (x:num->A) (m:num) = (a:A)) [7]
          from ASM_MESON_TAC [ARITH_RULE (parse_term "(m + n < p:num ==> m < p /\\ n < p)")];
        ~(?(n:num).
              !(m:num).
                  (n:num) < (m:num)
                  ==> (x:num->A) (m:num) IN (s:A->bool)) /\
        (?(n:num).
             !(m:num).
                 (n:num) < (m:num)
                 ==> (x:num->A) (m:num) IN (b:A) INSERT (s:A->bool))
        ==> (?(a:A).
                 !(n:num).
                     ?(m:num).
                         (n:num) < (m:num) /\
                         (x:num->A) (m:num) = (a:A)) [8]
          by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_INSERT; NOT_EXISTS_THM; NOT_FORALL_THM; NOT_IMP]),7;
      qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC
  (TAUT (parse_term "(~a /\\ c ==> b) ==> (a ==> b) ==> (c ==> b)"))),8;
      !(x':A) (s:A->bool).
          ((?(n:num).
                !(m:num).
                    (n:num) < (m:num)
                    ==> (x:num->A) (m:num) IN (s:A->bool))
           ==> (?(a:A).
                    !(n:num).
                        ?(m:num).
                            (n:num) < (m:num) /\
                            (x:num->A) (m:num) = (a:A)))
          ==> (?(n:num).
                   !(m:num).
                       (n:num) < (m:num)
                       ==> (x:num->A) (m:num) IN
                           (x':A) INSERT (s:A->bool))
          ==> (?(a:A).
                   !(n:num).
                       ?(m:num).
                           (n:num) < (m:num) /\
                           (x:num->A) (m:num) = (a:A)) [9]
        by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "b:A"; parse_term "s:A->bool"]),6;
      ((?(n:num). !(m:num). ~((n:num) < (m:num)))
       ==> (?(a:A).
                !(n:num).
                    ?(m:num).
                        (n:num) < (m:num) /\ (x:num->A) (m:num) = (a:A))) /\
      (!(x':A) (s:A->bool).
           ((?(n:num).
                 !(m:num).
                     (n:num) < (m:num)
                     ==> (x:num->A) (m:num) IN (s:A->bool))
            ==> (?(a:A).
                     !(n:num).
                         ?(m:num).
                             (n:num) < (m:num) /\
                             (x:num->A) (m:num) = (a:A)))
           ==> (?(n:num).
                    !(m:num).
                        (n:num) < (m:num)
                        ==> (x:num->A) (m:num) IN
                            (x':A) INSERT (s:A->bool))
           ==> (?(a:A).
                    !(n:num).
                        ?(m:num).
                            (n:num) < (m:num) /\
                            (x:num->A) (m:num) = (a:A))) [10]
        by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),5,9;
      ((?(n:num).
            !(m:num). (n:num) < (m:num) ==> (x:num->A) (m:num) IN {})
       ==> (?(a:A).
                !(n:num).
                    ?(m:num).
                        (n:num) < (m:num) /\ (x:num->A) (m:num) = (a:A))) /\
      (!(x':A) (s:A->bool).
           ((?(n:num).
                 !(m:num).
                     (n:num) < (m:num)
                     ==> (x:num->A) (m:num) IN (s:A->bool))
            ==> (?(a:A).
                     !(n:num).
                         ?(m:num).
                             (n:num) < (m:num) /\
                             (x:num->A) (m:num) = (a:A)))
           ==> (?(n:num).
                    !(m:num).
                        (n:num) < (m:num)
                        ==> (x:num->A) (m:num) IN
                            (x':A) INSERT (s:A->bool))
           ==> (?(a:A).
                    !(n:num).
                        ?(m:num).
                            (n:num) < (m:num) /\
                            (x:num->A) (m:num) = (a:A))) [11]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_IN_EMPTY]),10;
      !(s:A->bool).
          (FINITE:(A->bool)->bool) (s:A->bool)
          ==> (?(n:num).
                   !(m:num).
                       (n:num) < (m:num)
                       ==> (x:num->A) (m:num) IN (s:A->bool))
          ==> (?(a:A).
                   !(n:num).
                       ?(m:num).
                           (n:num) < (m:num) /\
                           (x:num->A) (m:num) = (a:A)) [12]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT),11;
      ?(a:A).
          !(n:num).
              ?(m:num). (n:num) < (m:num) /\ (x:num->A) (m:num) = (a:A) [13] by MIZ3_HOL_BRANCHES [""] 1 (SUBGOAL_THEN
  (parse_term
     "!s. FINITE s\n          ==> (?n:num. !m. n < m ==> (x(m) IN s))\n              ==> ?a:A. !n. ?m. n < m /\\ (x m = a)")
  (fun th -> ASM_MESON_TAC [th])),4,12;
      !(a:A).
          (!(n:num).
               ?(m:num).
                   (n:num) < (m:num) /\ (x:num->A) (m:num) = (a:A))
          ==> (?(f:num->num).
                   (subseq:(num->num)->bool) (f:num->num) /\
                   (!(n:num).
                        (x:num->A) ((f:num->num) (n:num)) = (a:A))) [14]
      proof
        let a be A;
        (!(n:num).
             ?(m:num). (n:num) < (m:num) /\ (x:num->A) (m:num) = (a:A))
        ==> (?(f:num->num).
                 (subseq:(num->num)->bool) (f:num->num) /\
                 (!(n:num). (x:num->A) ((f:num->num) (n:num)) = (a:A))) [15]
        proof
          assume !(n:num).
                     ?(m:num).
                         (n:num) < (m:num) /\
                         (x:num->A) (m:num) = (a:A) [16];
          (!(x:num->A).
               (!(n:num).
                    ?(m:num).
                        (n:num) < (m:num) /\
                        (\(x:A). (x:A) = (a:A)) ((x:num->A) (m:num)))
               ==> (?(f:num->num).
                        (subseq:(num->num)->bool) (f:num->num) /\
                        (!(n:num).
                             (\(x:A). (x:A) = (a:A))
                             ((x:num->A) ((f:num->num) (n:num))))))
          ==> (?(f:num->num).
                   (subseq:(num->num)->bool) (f:num->num) /\
                   (!(n:num).
                        (x:num->A) ((f:num->num) (n:num)) = (a:A))) [17]
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [])),4,16;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (ISPEC (parse_term "\\x:A. x = a") SEQUENCE_SUBSEQUENCE)),4,16,17;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),4,15;
      (?(a:A).
           !(n:num).
               ?(m:num).
                   (n:num) < (m:num) /\ (x:num->A) (m:num) = (a:A))
      ==> (?(a:A) (f:num->num).
               (subseq:(num->num)->bool) (f:num->num) /\
               (!(n:num). (x:num->A) ((f:num->num) (n:num)) = (a:A))) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MONO_EXISTS),4,14;
    qed
      by MIZ3_HOL_BRANCHES [""] 2 (SUBGOAL_THEN (parse_term "?a:A. !n. ?m:num. n < m /\\ (x m = a)") MP_TAC),4,13,18;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Term size (used as auxiliary notion).                                     *)
(* ------------------------------------------------------------------------- *)

let termsize_EXISTS = Miz3_inline.prove
 (`?termsize.
     (!x. termsize(V x) = 1) /\
     (!f args. termsize(Fn f args) = ITLIST (+) (MAP termsize args) 1)`,
  ("@binding:Logic/lpo.ml:140:4:termsize_EXISTS:0", {miz|?(termsize:term->num).
    (!(x:num). (termsize:term->num) ((V:num->term) (x:num)) = 1) /\
    (!(f:num) (args:(term)list).
         (termsize:term->num)
         ((Fn:num->(term)list->term) (f:num) (args:(term)list)) =
         (ITLIST:(num->num->num)->(num)list->num->num)
         ((+):num->num->num)
         ((MAP:(term->num)->(term)list->(num)list) (termsize:term->num)
         (args:(term)list))
         1) [1]
proof
  !(fn1:term->num).
      (?(fn0:(term)list->(num)list).
           (!(a:num). (fn1:term->num) ((V:num->term) (a:num)) = 1) /\
           (!(a0:num) (a1:(term)list).
                (fn1:term->num)
                ((Fn:num->(term)list->term) (a0:num) (a1:(term)list)) =
                (ITLIST:(num->num->num)->(num)list->num->num)
                ((+):num->num->num)
                ((fn0:(term)list->(num)list) (a1:(term)list))
                1) /\
           (fn0:(term)list->(num)list) [] = [] /\
           (!(a0:term) (a1:(term)list).
                (fn0:(term)list->(num)list)
                ((CONS:term->(term)list->(term)list) (a0:term)
                (a1:(term)list)) =
                (CONS:num->(num)list->(num)list)
                ((fn1:term->num) (a0:term))
                ((fn0:(term)list->(num)list) (a1:(term)list))))
      ==> (!(x:num). (fn1:term->num) ((V:num->term) (x:num)) = 1) /\
          (!(f:num) (args:(term)list).
               (fn1:term->num)
               ((Fn:num->(term)list->term) (f:num) (args:(term)list)) =
               (ITLIST:(num->num->num)->(num)list->num->num)
               ((+):num->num->num)
               ((MAP:(term->num)->(term)list->(num)list)
                (fn1:term->num)
               (args:(term)list))
               1) [2]
  proof
    let fn1 be term->num;
    !(fn0:(term)list->(num)list).
        (!(a0:term) (a1:(term)list).
             (fn0:(term)list->(num)list)
             ((CONS:term->(term)list->(term)list) (a0:term)
             (a1:(term)list)) =
             (CONS:num->(num)list->(num)list)
             ((fn1:term->num) (a0:term))
             ((fn0:(term)list->(num)list) (a1:(term)list)))
        ==> (fn0:(term)list->(num)list) [] = []
        ==> (!(a0:num) (a1:(term)list).
                 (fn1:term->num)
                 ((Fn:num->(term)list->term) (a0:num) (a1:(term)list)) =
                 (ITLIST:(num->num->num)->(num)list->num->num)
                 ((+):num->num->num)
                 ((fn0:(term)list->(num)list) (a1:(term)list))
                 1)
        ==> (!(a:num). (fn1:term->num) ((V:num->term) (a:num)) = 1)
        ==> (!(x:num). (fn1:term->num) ((V:num->term) (x:num)) = 1) /\
            (!(f:num) (args:(term)list).
                 (fn1:term->num)
                 ((Fn:num->(term)list->term) (f:num) (args:(term)list)) =
                 (ITLIST:(num->num->num)->(num)list->num->num)
                 ((+):num->num->num)
                 ((MAP:(term->num)->(term)list->(num)list)
                  (fn1:term->num)
                 (args:(term)list))
                 1) [3]
    proof
      let fn0 be (term)list->(num)list;
      assume !(a0:term) (a1:(term)list).
                 (fn0:(term)list->(num)list)
                 ((CONS:term->(term)list->(term)list) (a0:term)
                 (a1:(term)list)) =
                 (CONS:num->(num)list->(num)list)
                 ((fn1:term->num) (a0:term))
                 ((fn0:(term)list->(num)list) (a1:(term)list)) [4];
      assume (fn0:(term)list->(num)list) [] = [] [5];
      assume !(a0:num) (a1:(term)list).
                 (fn1:term->num)
                 ((Fn:num->(term)list->term) (a0:num) (a1:(term)list)) =
                 (ITLIST:(num->num->num)->(num)list->num->num)
                 ((+):num->num->num)
                 ((fn0:(term)list->(num)list) (a1:(term)list))
                 1 [6];
      assume !(a:num). (fn1:term->num) ((V:num->term) (a:num)) = 1 [7];
      (ITLIST:(num->num->num)->(num)list->num->num) ((+):num->num->num)
      ((fn0:(term)list->(num)list) [])
      1 =
      (ITLIST:(num->num->num)->(num)list->num->num) ((+):num->num->num)
      ((MAP:(term->num)->(term)list->(num)list) (fn1:term->num) [])
      1 [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [ITLIST; MAP]),7,6,5,4;
      !(h:term) (t:(term)list).
          (ITLIST:(num->num->num)->(num)list->num->num)
          ((+):num->num->num)
          ((fn0:(term)list->(num)list) (t:(term)list))
          1 =
          (ITLIST:(num->num->num)->(num)list->num->num)
          ((+):num->num->num)
          ((MAP:(term->num)->(term)list->(num)list) (fn1:term->num)
          (t:(term)list))
          1
          ==> (ITLIST:(num->num->num)->(num)list->num->num)
              ((+):num->num->num)
              ((fn0:(term)list->(num)list)
              ((CONS:term->(term)list->(term)list) (h:term)
              (t:(term)list)))
              1 =
              (ITLIST:(num->num->num)->(num)list->num->num)
              ((+):num->num->num)
              ((MAP:(term->num)->(term)list->(num)list) (fn1:term->num)
              ((CONS:term->(term)list->(term)list) (h:term)
              (t:(term)list)))
              1 [9]
      proof
        let h be term;
        let t be (term)list;
        assume (ITLIST:(num->num->num)->(num)list->num->num)
               ((+):num->num->num)
               ((fn0:(term)list->(num)list) (t:(term)list))
               1 =
               (ITLIST:(num->num->num)->(num)list->num->num)
               ((+):num->num->num)
               ((MAP:(term->num)->(term)list->(num)list)
                (fn1:term->num)
               (t:(term)list))
               1 [10];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [ITLIST; MAP]),7,6,5,4,10;
      !(args:(term)list).
          (ITLIST:(num->num->num)->(num)list->num->num)
          ((+):num->num->num)
          ((fn0:(term)list->(num)list) (args:(term)list))
          1 =
          (ITLIST:(num->num->num)->(num)list->num->num)
          ((+):num->num->num)
          ((MAP:(term->num)->(term)list->(num)list) (fn1:term->num)
          (args:(term)list))
          1 [11]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (LIST_INDUCT_TAC),7,6,5,4,8,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),7,6,5,4,11;
  qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),3;
  (?(fn1:term->num) (fn0:(term)list->(num)list).
       (!(a:num). (fn1:term->num) ((V:num->term) (a:num)) = 1) /\
       (!(a0:num) (a1:(term)list).
            (fn1:term->num)
            ((Fn:num->(term)list->term) (a0:num) (a1:(term)list)) =
            (ITLIST:(num->num->num)->(num)list->num->num)
            ((+):num->num->num)
            ((fn0:(term)list->(num)list) (a1:(term)list))
            1) /\
       (fn0:(term)list->(num)list) [] = [] /\
       (!(a0:term) (a1:(term)list).
            (fn0:(term)list->(num)list)
            ((CONS:term->(term)list->(term)list) (a0:term)
            (a1:(term)list)) =
            (CONS:num->(num)list->(num)list)
            ((fn1:term->num) (a0:term))
            ((fn0:(term)list->(num)list) (a1:(term)list))))
  ==> (?(termsize:term->num).
           (!(x:num). (termsize:term->num) ((V:num->term) (x:num)) = 1) /\
           (!(f:num) (args:(term)list).
                (termsize:term->num)
                ((Fn:num->(term)list->term) (f:num) (args:(term)list)) =
                (ITLIST:(num->num->num)->(num)list->num->num)
                ((+):num->num->num)
                ((MAP:(term->num)->(term)list->(num)list)
                 (termsize:term->num)
                (args:(term)list))
                1)) [12]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_EXISTS),2;
  (?(fn0:(term)list->(num)list) (fn1:term->num).
       (!(a:num). (fn1:term->num) ((V:num->term) (a:num)) = 1) /\
       (!(a0:num) (a1:(term)list).
            (fn1:term->num)
            ((Fn:num->(term)list->term) (a0:num) (a1:(term)list)) =
            (ITLIST:(num->num->num)->(num)list->num->num)
            ((+):num->num->num)
            ((fn0:(term)list->(num)list) (a1:(term)list))
            1) /\
       (fn0:(term)list->(num)list) [] = [] /\
       (!(a0:term) (a1:(term)list).
            (fn0:(term)list->(num)list)
            ((CONS:term->(term)list->(term)list) (a0:term)
            (a1:(term)list)) =
            (CONS:num->(num)list->(num)list)
            ((fn1:term->num) (a0:term))
            ((fn0:(term)list->(num)list) (a1:(term)list))))
  ==> (?(termsize:term->num).
           (!(x:num). (termsize:term->num) ((V:num->term) (x:num)) = 1) /\
           (!(f:num) (args:(term)list).
                (termsize:term->num)
                ((Fn:num->(term)list->term) (f:num) (args:(term)list)) =
                (ITLIST:(num->num->num)->(num)list->num->num)
                ((+):num->num->num)
                ((MAP:(term->num)->(term)list->(num)list)
                 (termsize:term->num)
                (args:(term)list))
                1)) [13]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SWAP_EXISTS_THM]),12;
  (?(fn0:(term)list->(num)list) (fn1:term->num).
       (!(a:num).
            (fn1:term->num) ((V:num->term) (a:num)) =
            (\(x:num). 1) (a:num)) /\
       (!(a0:num) (a1:(term)list).
            (fn1:term->num)
            ((Fn:num->(term)list->term) (a0:num) (a1:(term)list)) =
            (\(f:num) (args:(term)list) (ns:(num)list).
                 (ITLIST:(num->num->num)->(num)list->num->num)
                 ((+):num->num->num)
                 (ns:(num)list)
                 1)
            (a0:num)
            (a1:(term)list)
            ((fn0:(term)list->(num)list) (a1:(term)list))) /\
       (fn0:(term)list->(num)list) [] = [] /\
       (!(a0:term) (a1:(term)list).
            (fn0:(term)list->(num)list)
            ((CONS:term->(term)list->(term)list) (a0:term)
            (a1:(term)list)) =
            (\(t:term) (ts:(term)list) (n:num) (ns:(num)list).
                 (CONS:num->(num)list->(num)list) (n:num)
                 (ns:(num)list))
            (a0:term)
            (a1:(term)list)
            ((fn1:term->num) (a0:term))
            ((fn0:(term)list->(num)list) (a1:(term)list))))
  ==> (?(termsize:term->num).
           (!(x:num). (termsize:term->num) ((V:num->term) (x:num)) = 1) /\
           (!(f:num) (args:(term)list).
                (termsize:term->num)
                ((Fn:num->(term)list->term) (f:num) (args:(term)list)) =
                (ITLIST:(num->num->num)->(num)list->num->num)
                ((+):num->num->num)
                ((MAP:(term->num)->(term)list->(num)list)
                 (termsize:term->num)
                (args:(term)list))
                1)) [14]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [])),13;
qed by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (ISPECL
     [parse_term "\\x:num. 1";
     parse_term "\\(f:num) (args:term list) (ns:num list). ITLIST (+) ns 1";
     parse_term "[]:num list";
     parse_term "\\(t:term) (ts:term list) (n:num) (ns:num list). CONS n ns"]
     term_raw_RECURSION)),14;
|miz}));;

let termsize = new_specification ["termsize"] termsize_EXISTS;;

(* ------------------------------------------------------------------------- *)
(* Lexical extension of a relation, forcing equivalent list lengths.         *)
(* ------------------------------------------------------------------------- *)

let LEX_DEF = new_recursive_definition list_RECURSION
  `(LEX(<<) [] l <=> F) /\
   (LEX(<<) (CONS h t) l <=>
        if l = [] then F
        else if h << HD l then LENGTH t = LENGTH(TL l)
        else (h = HD l) /\ LEX(<<) t (TL l))`;;

let LEX = Miz3_inline.prove
 (`(LEX(<<) [] l <=> F) /\
   (LEX(<<) (CONS h1 t1) [] <=> F) /\
   (LEX(<<) (CONS h1 t1) (CONS h2 t2) <=>
        if h1 << h2 then LENGTH t1 = LENGTH t2
        else (h1 = h2) /\ LEX(<<) t1 t2)`,
  ("@binding:Logic/lpo.ml:167:4:LEX:0", {miz|parameter l t1 t2 be (?252424)list;
parameter h1 h2 be ?252424;
parameter << be ?252424->?252424->bool;
(LEX (<<) [] l <=> false) /\
(LEX (<<) (CONS h1 t1) [] <=> false) /\
(LEX (<<) (CONS h1 t1) (CONS h2 t2) <=>
 (if h1 << h2 then LENGTH t1 = LENGTH t2 else h1 = h2 /\ LEX (<<) t1 t2)) by REWRITE_TAC [LEX_DEF; NOT_CONS_NIL; HD; TL];
|miz}));;

let LEX_LENGTH = Miz3_inline.prove
 (`!l1 l2 R. LEX(R) l1 l2 ==> (LENGTH l1 = LENGTH l2)`,
  ("@binding:Logic/lpo.ml:175:4:LEX_LENGTH:0", {miz|!(l1:(?250786)list) (l2:(?250786)list) (R:?250786->?250786->bool).
    (LEX:(?250786->?250786->bool)->(?250786)list->(?250786)list->bool)
    (R:?250786->?250786->bool)
    (l1:(?250786)list)
    (l2:(?250786)list)
    ==> (LENGTH:(?250786)list->num) (l1:(?250786)list) =
        (LENGTH:(?250786)list->num) (l2:(?250786)list) [1]
proof
  !(l2:(?250786)list) (R:?250786->?250786->bool).
      (LEX:(?250786->?250786->bool)->(?250786)list->(?250786)list->bool)
      (R:?250786->?250786->bool)
      []
      (l2:(?250786)list)
      ==> (LENGTH:(?250786)list->num) [] =
          (LENGTH:(?250786)list->num) (l2:(?250786)list) [2]
    by REWRITE_TAC [LEX];
  !(h:?250786) (t:(?250786)list).
      (!(l2:(?250786)list) (R:?250786->?250786->bool).
           (LEX:(?250786->?250786->bool)->(?250786)list->(?250786)list->bool)
           (R:?250786->?250786->bool)
           (t:(?250786)list)
           (l2:(?250786)list)
           ==> (LENGTH:(?250786)list->num) (t:(?250786)list) =
               (LENGTH:(?250786)list->num) (l2:(?250786)list))
      ==> (!(l2:(?250786)list) (R:?250786->?250786->bool).
               (LEX:(?250786->?250786->bool)->(?250786)list->(?250786)list->bool)
               (R:?250786->?250786->bool)
               ((CONS:?250786->(?250786)list->(?250786)list)
                (h:?250786)
               (t:(?250786)list))
               (l2:(?250786)list)
               ==> (LENGTH:(?250786)list->num)
                   ((CONS:?250786->(?250786)list->(?250786)list)
                    (h:?250786)
                   (t:(?250786)list)) =
                   (LENGTH:(?250786)list->num) (l2:(?250786)list)) [3]
  proof
    let h be ?250786;
    let t be (?250786)list;
    assume !(l2:(?250786)list) (R:?250786->?250786->bool).
               (LEX:(?250786->?250786->bool)->(?250786)list->(?250786)list->bool)
               (R:?250786->?250786->bool)
               (t:(?250786)list)
               (l2:(?250786)list)
               ==> (LENGTH:(?250786)list->num) (t:(?250786)list) =
                   (LENGTH:(?250786)list->num) (l2:(?250786)list) [4];
    !(R:?250786->?250786->bool).
        (LEX:(?250786->?250786->bool)->(?250786)list->(?250786)list->bool)
        (R:?250786->?250786->bool)
        ((CONS:?250786->(?250786)list->(?250786)list) (h:?250786)
        (t:(?250786)list))
        []
        ==> (LENGTH:(?250786)list->num)
            ((CONS:?250786->(?250786)list->(?250786)list) (h:?250786)
            (t:(?250786)list)) =
            (LENGTH:(?250786)list->num) [] [5]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LEX]),4;
    !(h':?250786) (t':(?250786)list).
        (!(R:?250786->?250786->bool).
             (LEX:(?250786->?250786->bool)->(?250786)list->(?250786)list->bool)
             (R:?250786->?250786->bool)
             ((CONS:?250786->(?250786)list->(?250786)list) (h:?250786)
             (t:(?250786)list))
             (t':(?250786)list)
             ==> (LENGTH:(?250786)list->num)
                 ((CONS:?250786->(?250786)list->(?250786)list)
                  (h:?250786)
                 (t:(?250786)list)) =
                 (LENGTH:(?250786)list->num) (t':(?250786)list))
        ==> (!(R:?250786->?250786->bool).
                 (LEX:(?250786->?250786->bool)->(?250786)list->(?250786)list->bool)
                 (R:?250786->?250786->bool)
                 ((CONS:?250786->(?250786)list->(?250786)list)
                  (h:?250786)
                 (t:(?250786)list))
                 ((CONS:?250786->(?250786)list->(?250786)list)
                  (h':?250786)
                 (t':(?250786)list))
                 ==> (LENGTH:(?250786)list->num)
                     ((CONS:?250786->(?250786)list->(?250786)list)
                      (h:?250786)
                     (t:(?250786)list)) =
                     (LENGTH:(?250786)list->num)
                     ((CONS:?250786->(?250786)list->(?250786)list)
                      (h':?250786)
                     (t':(?250786)list))) [6]
    proof
      let h' be ?250786;
      let t' be (?250786)list;
      assume !(R:?250786->?250786->bool).
                 (LEX:(?250786->?250786->bool)->(?250786)list->(?250786)list->bool)
                 (R:?250786->?250786->bool)
                 ((CONS:?250786->(?250786)list->(?250786)list)
                  (h:?250786)
                 (t:(?250786)list))
                 (t':(?250786)list)
                 ==> (LENGTH:(?250786)list->num)
                     ((CONS:?250786->(?250786)list->(?250786)list)
                      (h:?250786)
                     (t:(?250786)list)) =
                     (LENGTH:(?250786)list->num) (t':(?250786)list) [7];
      !(R:?250786->?250786->bool).
          (if (R:?250786->?250786->bool) (h:?250786) (h':?250786)
           then (LENGTH:(?250786)list->num) (t:(?250786)list) =
                (LENGTH:(?250786)list->num) (t':(?250786)list)
           else (h:?250786) = (h':?250786) /\
                (LEX:(?250786->?250786->bool)->(?250786)list->(?250786)list->bool)
                (R:?250786->?250786->bool)
                (t:(?250786)list)
                (t':(?250786)list))
          ==> (LENGTH:(?250786)list->num)
              ((CONS:?250786->(?250786)list->(?250786)list) (h:?250786)
              (t:(?250786)list)) =
              (LENGTH:(?250786)list->num)
              ((CONS:?250786->(?250786)list->(?250786)list)
               (h':?250786)
              (t':(?250786)list)) [8]
      proof
        let R be ?250786->?250786->bool;
        (R:?250786->?250786->bool) (h:?250786) (h':?250786)
        ==> (LENGTH:(?250786)list->num) (t:(?250786)list) =
            (LENGTH:(?250786)list->num) (t':(?250786)list)
        ==> (LENGTH:(?250786)list->num)
            ((CONS:?250786->(?250786)list->(?250786)list) (h:?250786)
            (t:(?250786)list)) =
            (LENGTH:(?250786)list->num)
            ((CONS:?250786->(?250786)list->(?250786)list) (h':?250786)
            (t':(?250786)list)) [9]
        proof
          assume (R:?250786->?250786->bool) (h:?250786) (h':?250786) [10];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC [LENGTH]),4,7,10;
        ~(R:?250786->?250786->bool) (h:?250786) (h':?250786)
        ==> (h:?250786) = (h':?250786) /\
            (LEX:(?250786->?250786->bool)->(?250786)list->(?250786)list->bool)
            (R:?250786->?250786->bool)
            (t:(?250786)list)
            (t':(?250786)list)
        ==> (LENGTH:(?250786)list->num)
            ((CONS:?250786->(?250786)list->(?250786)list) (h:?250786)
            (t:(?250786)list)) =
            (LENGTH:(?250786)list->num)
            ((CONS:?250786->(?250786)list->(?250786)list) (h':?250786)
            (t':(?250786)list)) [11]
        proof
          assume ~(R:?250786->?250786->bool) (h:?250786) (h':?250786) [12];
          (h:?250786) = (h':?250786) /\
          (LEX:(?250786->?250786->bool)->(?250786)list->(?250786)list->bool)
          (R:?250786->?250786->bool)
          (t:(?250786)list)
          (t':(?250786)list)
          ==> (SUC:num->num)
              ((LENGTH:(?250786)list->num) (t:(?250786)list)) =
              (SUC:num->num)
              ((LENGTH:(?250786)list->num) (t':(?250786)list)) [13]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),4,7,12;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [LENGTH]),4,7,12,13;
      qed by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,7,9,11;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEX]),4,7,8;
    !(l2:(?250786)list) (R:?250786->?250786->bool).
        (LEX:(?250786->?250786->bool)->(?250786)list->(?250786)list->bool)
        (R:?250786->?250786->bool)
        ((CONS:?250786->(?250786)list->(?250786)list) (h:?250786)
        (t:(?250786)list))
        (l2:(?250786)list)
        ==> (LENGTH:(?250786)list->num)
            ((CONS:?250786->(?250786)list->(?250786)list) (h:?250786)
            (t:(?250786)list)) =
            (LENGTH:(?250786)list->num) (l2:(?250786)list) [14]
      by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),4,5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LEX]),4,14;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let MONO_LEX = Miz3_inline.prove
 (`(!x:A y:A. R x y ==> S x y) ==> LEX R x y ==> LEX S x y`,
  ("@binding:Logic/lpo.ml:182:4:MONO_LEX:0", {miz|parameter R S be A->A->bool;
parameter x y be (A)list;
(!(x:A) (y:A).
     (R:A->A->bool) (x:A) (y:A) ==> (S:A->A->bool) (x:A) (y:A))
==> (LEX:(A->A->bool)->(A)list->(A)list->bool) (R:A->A->bool)
    (x:(A)list)
    (y:(A)list)
==> (LEX:(A->A->bool)->(A)list->(A)list->bool) (S:A->A->bool)
    (x:(A)list)
    (y:(A)list) [1]
proof
  assume !(x:A) (y:A).
             (R:A->A->bool) (x:A) (y:A) ==> (S:A->A->bool) (x:A) (y:A) [2];
  !(y:(A)list).
      (LEX:(A->A->bool)->(A)list->(A)list->bool) (R:A->A->bool) []
      (y:(A)list)
      ==> (LEX:(A->A->bool)->(A)list->(A)list->bool) (S:A->A->bool) []
          (y:(A)list) [3] by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LEX]),2;
  !(h:A) (t:(A)list).
      (!(y:(A)list).
           (LEX:(A->A->bool)->(A)list->(A)list->bool) (R:A->A->bool)
           (t:(A)list)
           (y:(A)list)
           ==> (LEX:(A->A->bool)->(A)list->(A)list->bool)
               (S:A->A->bool)
               (t:(A)list)
               (y:(A)list))
      ==> (!(y:(A)list).
               (LEX:(A->A->bool)->(A)list->(A)list->bool)
               (R:A->A->bool)
               ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
               (y:(A)list)
               ==> (LEX:(A->A->bool)->(A)list->(A)list->bool)
                   (S:A->A->bool)
                   ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                   (y:(A)list)) [4]
  proof
    let h be A;
    let t be (A)list;
    assume !(y:(A)list).
               (LEX:(A->A->bool)->(A)list->(A)list->bool)
               (R:A->A->bool)
               (t:(A)list)
               (y:(A)list)
               ==> (LEX:(A->A->bool)->(A)list->(A)list->bool)
                   (S:A->A->bool)
                   (t:(A)list)
                   (y:(A)list) [5];
    (LEX:(A->A->bool)->(A)list->(A)list->bool) (R:A->A->bool)
    ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
    []
    ==> (LEX:(A->A->bool)->(A)list->(A)list->bool) (S:A->A->bool)
        ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
        [] [6] by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LEX]),2,5;
    !(h':A) (t':(A)list).
        ((LEX:(A->A->bool)->(A)list->(A)list->bool) (R:A->A->bool)
         ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
         (t':(A)list)
         ==> (LEX:(A->A->bool)->(A)list->(A)list->bool) (S:A->A->bool)
             ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
             (t':(A)list))
        ==> (LEX:(A->A->bool)->(A)list->(A)list->bool) (R:A->A->bool)
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
            ((CONS:A->(A)list->(A)list) (h':A) (t':(A)list))
        ==> (LEX:(A->A->bool)->(A)list->(A)list->bool) (S:A->A->bool)
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
            ((CONS:A->(A)list->(A)list) (h':A) (t':(A)list)) [7]
    proof
      let h' be A;
      let t' be (A)list;
      assume (LEX:(A->A->bool)->(A)list->(A)list->bool) (R:A->A->bool)
             ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
             (t':(A)list)
             ==> (LEX:(A->A->bool)->(A)list->(A)list->bool)
                 (S:A->A->bool)
                 ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
                 (t':(A)list) [8];
      ~(S:A->A->bool) (h:A) (h':A)
      ==> (R:A->A->bool) (h:A) (h':A)
      ==> (LENGTH:(A)list->num) (t:(A)list) =
          (LENGTH:(A)list->num) (t':(A)list)
      ==> (h:A) = (h':A) /\
          (LEX:(A->A->bool)->(A)list->(A)list->bool) (S:A->A->bool)
          (t:(A)list)
          (t':(A)list) [9]
      proof
        assume ~(S:A->A->bool) (h:A) (h':A) [10];
        assume (R:A->A->bool) (h:A) (h':A) [11];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LEX_LENGTH]),2,5,8,11,10;
      (S:A->A->bool) (h:A) (h':A)
      ==> ~(R:A->A->bool) (h:A) (h':A)
      ==> (h:A) = (h':A) /\
          (LEX:(A->A->bool)->(A)list->(A)list->bool) (R:A->A->bool)
          (t:(A)list)
          (t':(A)list)
      ==> (LENGTH:(A)list->num) (t:(A)list) =
          (LENGTH:(A)list->num) (t':(A)list) [12]
      proof
        assume (S:A->A->bool) (h:A) (h':A) [13];
        assume ~(R:A->A->bool) (h:A) (h':A) [14];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LEX_LENGTH]),2,5,8,14,13;
      ~(S:A->A->bool) (h:A) (h':A)
      ==> ~(R:A->A->bool) (h:A) (h':A)
      ==> (h:A) = (h':A) /\
          (LEX:(A->A->bool)->(A)list->(A)list->bool) (R:A->A->bool)
          (t:(A)list)
          (t':(A)list)
      ==> (h:A) = (h':A) /\
          (LEX:(A->A->bool)->(A)list->(A)list->bool) (S:A->A->bool)
          (t:(A)list)
          (t':(A)list) [15]
      proof
        assume ~(S:A->A->bool) (h:A) (h':A) [16];
        assume ~(R:A->A->bool) (h:A) (h':A) [17];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LEX_LENGTH]),2,5,8,17,16;
      (if (R:A->A->bool) (h:A) (h':A)
       then (LENGTH:(A)list->num) (t:(A)list) =
            (LENGTH:(A)list->num) (t':(A)list)
       else (h:A) = (h':A) /\
            (LEX:(A->A->bool)->(A)list->(A)list->bool) (R:A->A->bool)
            (t:(A)list)
            (t':(A)list))
      ==> (if (S:A->A->bool) (h:A) (h':A)
           then (LENGTH:(A)list->num) (t:(A)list) =
                (LENGTH:(A)list->num) (t':(A)list)
           else (h:A) = (h':A) /\
                (LEX:(A->A->bool)->(A)list->(A)list->bool)
                (S:A->A->bool)
                (t:(A)list)
                (t':(A)list)) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),2,5,8,9,12,15;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LEX]),2,5,8,18;
    !(y:(A)list).
        (LEX:(A->A->bool)->(A)list->(A)list->bool) (R:A->A->bool)
        ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
        (y:(A)list)
        ==> (LEX:(A->A->bool)->(A)list->(A)list->bool) (S:A->A->bool)
            ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))
            (y:(A)list) [19]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (LIST_INDUCT_TAC),2,5,6,7;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEX]),2,5,19;
  !(x:(A)list) (y:(A)list).
      (LEX:(A->A->bool)->(A)list->(A)list->bool) (R:A->A->bool)
      (x:(A)list)
      (y:(A)list)
      ==> (LEX:(A->A->bool)->(A)list->(A)list->bool) (S:A->A->bool)
          (x:(A)list)
          (y:(A)list) [20]
    by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),2,3,4;
  !(y:(A)list).
      (LEX:(A->A->bool)->(A)list->(A)list->bool) (R:A->A->bool)
      (x:(A)list)
      (y:(A)list)
      ==> (LEX:(A->A->bool)->(A)list->(A)list->bool) (S:A->A->bool)
          (x:(A)list)
          (y:(A)list) [21]
    by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "x:A list"), (parse_term "x:A list"))),2,20;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "y:A list"), (parse_term "y:A list"))),2,21;
|miz}));;

monotonicity_theorems := MONO_LEX::(!monotonicity_theorems);;

let LEX_MAP = Miz3_inline.prove
 (`!l1 l2. LEX (\x y. R (f x) (f y)) l1 l2 ==> LEX R (MAP f l1) (MAP f l2)`,
  ("@binding:Logic/lpo.ml:192:4:LEX_MAP:0", {miz|parameter R be ?250859->?250859->bool;
parameter f be ?250847->?250859;
!(l1:(?250847)list) (l2:(?250847)list).
    (LEX:(?250847->?250847->bool)->(?250847)list->(?250847)list->bool)
    (\(x:?250847) (y:?250847).
         (R:?250859->?250859->bool) ((f:?250847->?250859) (x:?250847))
         ((f:?250847->?250859) (y:?250847)))
    (l1:(?250847)list)
    (l2:(?250847)list)
    ==> (LEX:(?250859->?250859->bool)->(?250859)list->(?250859)list->bool)
        (R:?250859->?250859->bool)
        ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
         (f:?250847->?250859)
        (l1:(?250847)list))
        ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
         (f:?250847->?250859)
        (l2:(?250847)list)) [1]
proof
  !(l2:(?250847)list).
      (LEX:(?250847->?250847->bool)->(?250847)list->(?250847)list->bool)
      (\(x:?250847) (y:?250847).
           (R:?250859->?250859->bool)
           ((f:?250847->?250859) (x:?250847))
           ((f:?250847->?250859) (y:?250847)))
      []
      (l2:(?250847)list)
      ==> (LEX:(?250859->?250859->bool)->(?250859)list->(?250859)list->bool)
          (R:?250859->?250859->bool)
          ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
           (f:?250847->?250859)
          [])
          ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
           (f:?250847->?250859)
          (l2:(?250847)list)) [2] by REWRITE_TAC [LEX; MAP];
  !(h:?250847) (t:(?250847)list).
      (!(l2:(?250847)list).
           (LEX:(?250847->?250847->bool)->(?250847)list->(?250847)list->bool)
           (\(x:?250847) (y:?250847).
                (R:?250859->?250859->bool)
                ((f:?250847->?250859) (x:?250847))
                ((f:?250847->?250859) (y:?250847)))
           (t:(?250847)list)
           (l2:(?250847)list)
           ==> (LEX:(?250859->?250859->bool)->(?250859)list->(?250859)list->bool)
               (R:?250859->?250859->bool)
               ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
                (f:?250847->?250859)
               (t:(?250847)list))
               ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
                (f:?250847->?250859)
               (l2:(?250847)list)))
      ==> (!(l2:(?250847)list).
               (LEX:(?250847->?250847->bool)->(?250847)list->(?250847)list->bool)
               (\(x:?250847) (y:?250847).
                    (R:?250859->?250859->bool)
                    ((f:?250847->?250859) (x:?250847))
                    ((f:?250847->?250859) (y:?250847)))
               ((CONS:?250847->(?250847)list->(?250847)list)
                (h:?250847)
               (t:(?250847)list))
               (l2:(?250847)list)
               ==> (LEX:(?250859->?250859->bool)->(?250859)list->(?250859)list->bool)
                   (R:?250859->?250859->bool)
                   ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
                    (f:?250847->?250859)
                   ((CONS:?250847->(?250847)list->(?250847)list)
                    (h:?250847)
                   (t:(?250847)list)))
                   ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
                    (f:?250847->?250859)
                   (l2:(?250847)list))) [3]
  proof
    let h be ?250847;
    let t be (?250847)list;
    assume !(l2:(?250847)list).
               (LEX:(?250847->?250847->bool)->(?250847)list->(?250847)list->bool)
               (\(x:?250847) (y:?250847).
                    (R:?250859->?250859->bool)
                    ((f:?250847->?250859) (x:?250847))
                    ((f:?250847->?250859) (y:?250847)))
               (t:(?250847)list)
               (l2:(?250847)list)
               ==> (LEX:(?250859->?250859->bool)->(?250859)list->(?250859)list->bool)
                   (R:?250859->?250859->bool)
                   ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
                    (f:?250847->?250859)
                   (t:(?250847)list))
                   ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
                    (f:?250847->?250859)
                   (l2:(?250847)list)) [4];
    (LEX:(?250847->?250847->bool)->(?250847)list->(?250847)list->bool)
    (\(x:?250847) (y:?250847).
         (R:?250859->?250859->bool) ((f:?250847->?250859) (x:?250847))
         ((f:?250847->?250859) (y:?250847)))
    ((CONS:?250847->(?250847)list->(?250847)list) (h:?250847)
    (t:(?250847)list))
    []
    ==> (LEX:(?250859->?250859->bool)->(?250859)list->(?250859)list->bool)
        (R:?250859->?250859->bool)
        ((CONS:?250859->(?250859)list->(?250859)list)
         ((f:?250847->?250859) (h:?250847))
        ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
         (f:?250847->?250859)
        (t:(?250847)list)))
        ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
         (f:?250847->?250859)
        []) [5] by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LEX; MAP]),4;
    !(h':?250847) (t':(?250847)list).
        ((LEX:(?250847->?250847->bool)->(?250847)list->(?250847)list->bool)
         (\(x:?250847) (y:?250847).
              (R:?250859->?250859->bool)
              ((f:?250847->?250859) (x:?250847))
              ((f:?250847->?250859) (y:?250847)))
         ((CONS:?250847->(?250847)list->(?250847)list) (h:?250847)
         (t:(?250847)list))
         (t':(?250847)list)
         ==> (LEX:(?250859->?250859->bool)->(?250859)list->(?250859)list->bool)
             (R:?250859->?250859->bool)
             ((CONS:?250859->(?250859)list->(?250859)list)
              ((f:?250847->?250859) (h:?250847))
             ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
              (f:?250847->?250859)
             (t:(?250847)list)))
             ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
              (f:?250847->?250859)
             (t':(?250847)list)))
        ==> (LEX:(?250847->?250847->bool)->(?250847)list->(?250847)list->bool)
            (\(x:?250847) (y:?250847).
                 (R:?250859->?250859->bool)
                 ((f:?250847->?250859) (x:?250847))
                 ((f:?250847->?250859) (y:?250847)))
            ((CONS:?250847->(?250847)list->(?250847)list) (h:?250847)
            (t:(?250847)list))
            ((CONS:?250847->(?250847)list->(?250847)list) (h':?250847)
            (t':(?250847)list))
        ==> (LEX:(?250859->?250859->bool)->(?250859)list->(?250859)list->bool)
            (R:?250859->?250859->bool)
            ((CONS:?250859->(?250859)list->(?250859)list)
             ((f:?250847->?250859) (h:?250847))
            ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
             (f:?250847->?250859)
            (t:(?250847)list)))
            ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
             (f:?250847->?250859)
            ((CONS:?250847->(?250847)list->(?250847)list) (h':?250847)
            (t':(?250847)list))) [6]
    proof
      let h' be ?250847;
      let t' be (?250847)list;
      assume (LEX:(?250847->?250847->bool)->(?250847)list->(?250847)list->bool)
             (\(x:?250847) (y:?250847).
                  (R:?250859->?250859->bool)
                  ((f:?250847->?250859) (x:?250847))
                  ((f:?250847->?250859) (y:?250847)))
             ((CONS:?250847->(?250847)list->(?250847)list) (h:?250847)
             (t:(?250847)list))
             (t':(?250847)list)
             ==> (LEX:(?250859->?250859->bool)->(?250859)list->(?250859)list->bool)
                 (R:?250859->?250859->bool)
                 ((CONS:?250859->(?250859)list->(?250859)list)
                  ((f:?250847->?250859) (h:?250847))
                 ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
                  (f:?250847->?250859)
                 (t:(?250847)list)))
                 ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
                  (f:?250847->?250859)
                 (t':(?250847)list)) [7];
      (R:?250859->?250859->bool) ((f:?250847->?250859) (h:?250847))
      ((f:?250847->?250859) (h':?250847))
      ==> (LENGTH:(?250847)list->num) (t:(?250847)list) =
          (LENGTH:(?250847)list->num) (t':(?250847)list)
      ==> (if (T:bool)
           then (LENGTH:(?250859)list->num)
                ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
                 (f:?250847->?250859)
                (t:(?250847)list)) =
                (LENGTH:(?250859)list->num)
                ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
                 (f:?250847->?250859)
                (t':(?250847)list))
           else (f:?250847->?250859) (h:?250847) =
                (f:?250847->?250859) (h':?250847) /\
                (LEX:(?250859->?250859->bool)->(?250859)list->(?250859)list->bool)
                (R:?250859->?250859->bool)
                ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
                 (f:?250847->?250859)
                (t:(?250847)list))
                ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
                 (f:?250847->?250859)
                (t':(?250847)list))) [8]
      proof
        assume (R:?250859->?250859->bool)
               ((f:?250847->?250859) (h:?250847))
               ((f:?250847->?250859) (h':?250847)) [9];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [LENGTH_MAP]),4,7,9;
      ~(R:?250859->?250859->bool) ((f:?250847->?250859) (h:?250847))
       ((f:?250847->?250859) (h':?250847))
      ==> (h:?250847) = (h':?250847) /\
          (LEX:(?250847->?250847->bool)->(?250847)list->(?250847)list->bool)
          (\(x:?250847) (y:?250847).
               (R:?250859->?250859->bool)
               ((f:?250847->?250859) (x:?250847))
               ((f:?250847->?250859) (y:?250847)))
          (t:(?250847)list)
          (t':(?250847)list)
      ==> (if (F:bool)
           then (LENGTH:(?250859)list->num)
                ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
                 (f:?250847->?250859)
                (t:(?250847)list)) =
                (LENGTH:(?250859)list->num)
                ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
                 (f:?250847->?250859)
                (t':(?250847)list))
           else (f:?250847->?250859) (h:?250847) =
                (f:?250847->?250859) (h':?250847) /\
                (LEX:(?250859->?250859->bool)->(?250859)list->(?250859)list->bool)
                (R:?250859->?250859->bool)
                ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
                 (f:?250847->?250859)
                (t:(?250847)list))
                ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
                 (f:?250847->?250859)
                (t':(?250847)list))) [10]
      proof
        assume ~(R:?250859->?250859->bool)
                ((f:?250847->?250859) (h:?250847))
                ((f:?250847->?250859) (h':?250847)) [11];
        (h:?250847) = (h':?250847) /\
        (LEX:(?250847->?250847->bool)->(?250847)list->(?250847)list->bool)
        (\(x:?250847) (y:?250847).
             (R:?250859->?250859->bool)
             ((f:?250847->?250859) (x:?250847))
             ((f:?250847->?250859) (y:?250847)))
        (t:(?250847)list)
        (t':(?250847)list)
        ==> (f:?250847->?250859) (h:?250847) =
            (f:?250847->?250859) (h':?250847) /\
            (LEX:(?250859->?250859->bool)->(?250859)list->(?250859)list->bool)
            (R:?250859->?250859->bool)
            ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
             (f:?250847->?250859)
            (t:(?250847)list))
            ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
             (f:?250847->?250859)
            (t':(?250847)list)) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC []),4,7,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [LENGTH_MAP]),4,7,11,12;
      (if (R:?250859->?250859->bool) ((f:?250847->?250859) (h:?250847))
          ((f:?250847->?250859) (h':?250847))
       then (LENGTH:(?250847)list->num) (t:(?250847)list) =
            (LENGTH:(?250847)list->num) (t':(?250847)list)
       else (h:?250847) = (h':?250847) /\
            (LEX:(?250847->?250847->bool)->(?250847)list->(?250847)list->bool)
            (\(x:?250847) (y:?250847).
                 (R:?250859->?250859->bool)
                 ((f:?250847->?250859) (x:?250847))
                 ((f:?250847->?250859) (y:?250847)))
            (t:(?250847)list)
            (t':(?250847)list))
      ==> (if (R:?250859->?250859->bool)
              ((f:?250847->?250859) (h:?250847))
              ((f:?250847->?250859) (h':?250847))
           then (LENGTH:(?250859)list->num)
                ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
                 (f:?250847->?250859)
                (t:(?250847)list)) =
                (LENGTH:(?250859)list->num)
                ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
                 (f:?250847->?250859)
                (t':(?250847)list))
           else (f:?250847->?250859) (h:?250847) =
                (f:?250847->?250859) (h':?250847) /\
                (LEX:(?250859->?250859->bool)->(?250859)list->(?250859)list->bool)
                (R:?250859->?250859->bool)
                ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
                 (f:?250847->?250859)
                (t:(?250847)list))
                ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
                 (f:?250847->?250859)
                (t':(?250847)list))) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),4,7,8,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEX; MAP]),4,7,13;
    !(l2:(?250847)list).
        (LEX:(?250847->?250847->bool)->(?250847)list->(?250847)list->bool)
        (\(x:?250847) (y:?250847).
             (R:?250859->?250859->bool)
             ((f:?250847->?250859) (x:?250847))
             ((f:?250847->?250859) (y:?250847)))
        ((CONS:?250847->(?250847)list->(?250847)list) (h:?250847)
        (t:(?250847)list))
        (l2:(?250847)list)
        ==> (LEX:(?250859->?250859->bool)->(?250859)list->(?250859)list->bool)
            (R:?250859->?250859->bool)
            ((CONS:?250859->(?250859)list->(?250859)list)
             ((f:?250847->?250859) (h:?250847))
            ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
             (f:?250847->?250859)
            (t:(?250847)list)))
            ((MAP:(?250847->?250859)->(?250847)list->(?250859)list)
             (f:?250847->?250859)
            (l2:(?250847)list)) [14]
      by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),4,5,6;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LEX; MAP]),4,14;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

let LEX_REFL = Miz3_inline.prove
 (`!R l. (!x. MEM x l ==> ~(R x x)) ==> ~(LEX(R) l l)`,
  ("@binding:Logic/lpo.ml:198:4:LEX_REFL:0", {miz|!(R:?250881->?250881->bool) (l:(?250881)list).
    (!(x:?250881).
         (MEM:?250881->(?250881)list->bool) (x:?250881)
         (l:(?250881)list)
         ==> ~(R:?250881->?250881->bool) (x:?250881) (x:?250881))
    ==> ~(LEX:(?250881->?250881->bool)->(?250881)list->(?250881)list->bool)
         (R:?250881->?250881->bool)
         (l:(?250881)list)
         (l:(?250881)list) [1]
proof
  let R be ?250881->?250881->bool;
  (!(x:?250881).
       (MEM:?250881->(?250881)list->bool) (x:?250881) []
       ==> ~(R:?250881->?250881->bool) (x:?250881) (x:?250881))
  ==> ~(LEX:(?250881->?250881->bool)->(?250881)list->(?250881)list->bool)
       (R:?250881->?250881->bool)
       []
       [] [2] by ASM_REWRITE_TAC [LEX; MEM];
  !(h:?250881) (t:(?250881)list).
      ((!(x:?250881).
            (MEM:?250881->(?250881)list->bool) (x:?250881)
            (t:(?250881)list)
            ==> ~(R:?250881->?250881->bool) (x:?250881) (x:?250881))
       ==> ~(LEX:(?250881->?250881->bool)->(?250881)list->(?250881)list->bool)
            (R:?250881->?250881->bool)
            (t:(?250881)list)
            (t:(?250881)list))
      ==> (!(x:?250881).
               (MEM:?250881->(?250881)list->bool) (x:?250881)
               ((CONS:?250881->(?250881)list->(?250881)list)
                (h:?250881)
               (t:(?250881)list))
               ==> ~(R:?250881->?250881->bool) (x:?250881) (x:?250881))
      ==> ~(LEX:(?250881->?250881->bool)->(?250881)list->(?250881)list->bool)
           (R:?250881->?250881->bool)
           ((CONS:?250881->(?250881)list->(?250881)list) (h:?250881)
           (t:(?250881)list))
           ((CONS:?250881->(?250881)list->(?250881)list) (h:?250881)
           (t:(?250881)list)) [3]
  proof
    let h be ?250881;
    let t be (?250881)list;
    assume (!(x:?250881).
                (MEM:?250881->(?250881)list->bool) (x:?250881)
                (t:(?250881)list)
                ==> ~(R:?250881->?250881->bool) (x:?250881) (x:?250881))
           ==> ~(LEX:(?250881->?250881->bool)->(?250881)list->(?250881)list->bool)
                (R:?250881->?250881->bool)
                (t:(?250881)list)
                (t:(?250881)list) [4];
    (R:?250881->?250881->bool) (h:?250881) (h:?250881)
    ==> (!(x:?250881).
             (x:?250881) = (h:?250881) \/
             (MEM:?250881->(?250881)list->bool) (x:?250881)
             (t:(?250881)list)
             ==> ~(R:?250881->?250881->bool) (x:?250881) (x:?250881))
    ==> ~(T:bool) [5]
    proof
      assume (R:?250881->?250881->bool) (h:?250881) (h:?250881) [6];
      ~(!(x:?250881).
            (x:?250881) = (h:?250881) \/
            (MEM:?250881->(?250881)list->bool) (x:?250881)
            (t:(?250881)list)
            ==> ~(R:?250881->?250881->bool) (x:?250881) (x:?250881)) [7]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,6;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC []),4,6,7;
    ~(R:?250881->?250881->bool) (h:?250881) (h:?250881)
    ==> (!(x:?250881).
             (x:?250881) = (h:?250881) \/
             (MEM:?250881->(?250881)list->bool) (x:?250881)
             (t:(?250881)list)
             ==> ~(R:?250881->?250881->bool) (x:?250881) (x:?250881))
    ==> ~(LEX:(?250881->?250881->bool)->(?250881)list->(?250881)list->bool)
         (R:?250881->?250881->bool)
         (t:(?250881)list)
         (t:(?250881)list) [8]
    proof
      assume ~(R:?250881->?250881->bool) (h:?250881) (h:?250881) [9];
      (!(x:?250881).
           (x:?250881) = (h:?250881) \/
           (MEM:?250881->(?250881)list->bool) (x:?250881)
           (t:(?250881)list)
           ==> ~(R:?250881->?250881->bool) (x:?250881) (x:?250881))
      ==> ~(LEX:(?250881->?250881->bool)->(?250881)list->(?250881)list->bool)
           (R:?250881->?250881->bool)
           (t:(?250881)list)
           (t:(?250881)list) [10]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),4,9;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC []),4,9,10;
    (!(x:?250881).
         (x:?250881) = (h:?250881) \/
         (MEM:?250881->(?250881)list->bool) (x:?250881)
         (t:(?250881)list)
         ==> ~(R:?250881->?250881->bool) (x:?250881) (x:?250881))
    ==> ~(if (R:?250881->?250881->bool) (h:?250881) (h:?250881)
          then (T:bool)
          else (LEX:(?250881->?250881->bool)->(?250881)list->(?250881)list->bool)
               (R:?250881->?250881->bool)
               (t:(?250881)list)
               (t:(?250881)list)) [11]
      by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),4,5,8;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [LEX; MEM]),4,11;
qed by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Stronger variant of WF preservation under lexicographic extension.        *)
(* ------------------------------------------------------------------------- *)

let LEX_LENGTH_CHAIN = Miz3_inline.prove
 (`!lis R. (!n. LEX(R) (lis(SUC n)) (lis n))
           ==> !n. LENGTH(lis(n)) = LENGTH(lis(0))`,
  ("@binding:Logic/lpo.ml:207:4:LEX_LENGTH_CHAIN:0", {miz|!(lis:num->(?250906)list) (R:?250906->?250906->bool).
    (!(n:num).
         (LEX:(?250906->?250906->bool)->(?250906)list->(?250906)list->bool)
         (R:?250906->?250906->bool)
         ((lis:num->(?250906)list) ((SUC:num->num) (n:num)))
         ((lis:num->(?250906)list) (n:num)))
    ==> (!(n:num).
             (LENGTH:(?250906)list->num)
             ((lis:num->(?250906)list) (n:num)) =
             (LENGTH:(?250906)list->num) ((lis:num->(?250906)list) 0)) [1]
proof
  !(R:?250906->?250906->bool) (lis:num->(?250906)list).
      (!(n:num).
           (LEX:(?250906->?250906->bool)->(?250906)list->(?250906)list->bool)
           (R:?250906->?250906->bool)
           ((lis:num->(?250906)list) ((SUC:num->num) (n:num)))
           ((lis:num->(?250906)list) (n:num)))
      ==> (!(n:num).
               (LENGTH:(?250906)list->num)
               ((lis:num->(?250906)list) (n:num)) =
               (LENGTH:(?250906)list->num) ((lis:num->(?250906)list) 0)) [2]
  proof
    let R be ?250906->?250906->bool;
    let lis be num->(?250906)list;
    (!(n:num).
         (LEX:(?250906->?250906->bool)->(?250906)list->(?250906)list->bool)
         (R:?250906->?250906->bool)
         ((lis:num->(?250906)list) ((SUC:num->num) (n:num)))
         ((lis:num->(?250906)list) (n:num)))
    ==> (!(n:num).
             (LENGTH:(?250906)list->num)
             ((lis:num->(?250906)list) (n:num)) =
             (LENGTH:(?250906)list->num) ((lis:num->(?250906)list) 0)) [3]
    proof
      assume !(n:num).
                 (LEX:(?250906->?250906->bool)->(?250906)list->(?250906)list->bool)
                 (R:?250906->?250906->bool)
                 ((lis:num->(?250906)list) ((SUC:num->num) (n:num)))
                 ((lis:num->(?250906)list) (n:num)) [4];
      (LENGTH:(?250906)list->num) ((lis:num->(?250906)list) 0) =
      (LENGTH:(?250906)list->num) ((lis:num->(?250906)list) 0) [5]
        by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC []),4;
      !(n:num).
          (LENGTH:(?250906)list->num)
          ((lis:num->(?250906)list) (n:num)) =
          (LENGTH:(?250906)list->num) ((lis:num->(?250906)list) 0)
          ==> (LENGTH:(?250906)list->num)
              ((lis:num->(?250906)list) ((SUC:num->num) (n:num))) =
              (LENGTH:(?250906)list->num) ((lis:num->(?250906)list) 0) [6]
      proof
        let n be num;
        assume (LENGTH:(?250906)list->num)
               ((lis:num->(?250906)list) (n:num)) =
               (LENGTH:(?250906)list->num) ((lis:num->(?250906)list) 0) [7];
        (LENGTH:(?250906)list->num)
        ((lis:num->(?250906)list) ((SUC:num->num) (n:num))) =
        (LENGTH:(?250906)list->num) ((lis:num->(?250906)list) 0) [8]
          by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LEX_LENGTH]),4,7;
      qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC []),4,7,8;
    qed by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,5,6;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let WF_LEX_STRONG_INDUCT = Miz3_inline.prove
 (`!n lis. (LENGTH(lis 0) = n)
           ==> ~((!n a:A. MEM a (lis n) ==> ~(NONWF(R) a)) /\
                 (!n. LEX(R) (lis(SUC n)) (lis n)))`,
  ("@binding:Logic/lpo.ml:213:4:WF_LEX_STRONG_INDUCT:0", {miz|parameter R be A->A->bool;
!(n:num) (lis:num->(A)list).
    (LENGTH:(A)list->num) ((lis:num->(A)list) 0) = (n:num)
    ==> ~((!(n:num) (a:A).
               (MEM:A->(A)list->bool) (a:A)
               ((lis:num->(A)list) (n:num))
               ==> ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (a:A)) /\
          (!(n:num).
               (LEX:(A->A->bool)->(A)list->(A)list->bool)
               (R:A->A->bool)
               ((lis:num->(A)list) ((SUC:num->num) (n:num)))
               ((lis:num->(A)list) (n:num)))) [1]
proof
  !(lis:num->(A)list).
      (!(n:num).
           (LEX:(A->A->bool)->(A)list->(A)list->bool) (R:A->A->bool)
           ((lis:num->(A)list) ((SUC:num->num) (n:num)))
           ((lis:num->(A)list) (n:num)))
      ==> (!(n:num) (a:A).
               (MEM:A->(A)list->bool) (a:A)
               ((lis:num->(A)list) (n:num))
               ==> ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (a:A))
      ==> (LENGTH:(A)list->num) ((lis:num->(A)list) 0) = 0
      ==> (F:bool) [2]
  proof
    let lis be num->(A)list;
    assume !(n:num).
               (LEX:(A->A->bool)->(A)list->(A)list->bool)
               (R:A->A->bool)
               ((lis:num->(A)list) ((SUC:num->num) (n:num)))
               ((lis:num->(A)list) (n:num)) [3];
    assume !(n:num) (a:A).
               (MEM:A->(A)list->bool) (a:A)
               ((lis:num->(A)list) (n:num))
               ==> ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (a:A) [4];
    assume (LENGTH:(A)list->num) ((lis:num->(A)list) 0) = 0 [5];
    (!(n:num).
         (LENGTH:(A)list->num) ((lis:num->(A)list) (n:num)) =
         (LENGTH:(A)list->num) ((lis:num->(A)list) 0))
    ==> (F:bool) [6]
    proof
      assume !(n:num).
                 (LENGTH:(A)list->num) ((lis:num->(A)list) (n:num)) =
                 (LENGTH:(A)list->num) ((lis:num->(A)list) 0) [7];
      ~(!(n:num). (lis:num->(A)list) (n:num) = []) [8]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [LEX]),5,4,3;
      (!(n:num).
           (LENGTH:(A)list->num) ((lis:num->(A)list) (n:num)) =
           (LENGTH:(A)list->num) ((lis:num->(A)list) 0))
      ==> (F:bool) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [LENGTH_EQ_NIL]),5,4,3,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!n. LENGTH (lis n :(A)list) = LENGTH (lis 0)")),5,4,3,7,9;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (MATCH_MP LEX_LENGTH_CHAIN))),5,4,3,6;
  !(lis:num->(A)list).
      (LENGTH:(A)list->num) ((lis:num->(A)list) 0) = 0
      ==> ~((!(n:num) (a:A).
                 (MEM:A->(A)list->bool) (a:A)
                 ((lis:num->(A)list) (n:num))
                 ==> ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                      (a:A)) /\
            (!(n:num).
                 (LEX:(A->A->bool)->(A)list->(A)list->bool)
                 (R:A->A->bool)
                 ((lis:num->(A)list) ((SUC:num->num) (n:num)))
                 ((lis:num->(A)list) (n:num)))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
  !(n:num).
      (!(lis:num->(A)list).
           (LENGTH:(A)list->num) ((lis:num->(A)list) 0) = (n:num)
           ==> ~((!(n:num) (a:A).
                      (MEM:A->(A)list->bool) (a:A)
                      ((lis:num->(A)list) (n:num))
                      ==> ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                           (a:A)) /\
                 (!(n:num).
                      (LEX:(A->A->bool)->(A)list->(A)list->bool)
                      (R:A->A->bool)
                      ((lis:num->(A)list) ((SUC:num->num) (n:num)))
                      ((lis:num->(A)list) (n:num)))))
      ==> (!(lis:num->(A)list).
               (LENGTH:(A)list->num) ((lis:num->(A)list) 0) =
               (SUC:num->num) (n:num)
               ==> ~((!(n:num) (a:A).
                          (MEM:A->(A)list->bool) (a:A)
                          ((lis:num->(A)list) (n:num))
                          ==> ~(NONWF:(A->A->bool)->A->bool)
                               (R:A->A->bool)
                               (a:A)) /\
                     (!(n:num).
                          (LEX:(A->A->bool)->(A)list->(A)list->bool)
                          (R:A->A->bool)
                          ((lis:num->(A)list) ((SUC:num->num) (n:num)))
                          ((lis:num->(A)list) (n:num))))) [11]
  proof
    let n be num;
    assume !(lis:num->(A)list).
               (LENGTH:(A)list->num) ((lis:num->(A)list) 0) = (n:num)
               ==> ~((!(n:num) (a:A).
                          (MEM:A->(A)list->bool) (a:A)
                          ((lis:num->(A)list) (n:num))
                          ==> ~(NONWF:(A->A->bool)->A->bool)
                               (R:A->A->bool)
                               (a:A)) /\
                     (!(n:num).
                          (LEX:(A->A->bool)->(A)list->(A)list->bool)
                          (R:A->A->bool)
                          ((lis:num->(A)list) ((SUC:num->num) (n:num)))
                          ((lis:num->(A)list) (n:num)))) [12];
    !(lis:num->(A)list).
        (!(n:num).
             (LEX:(A->A->bool)->(A)list->(A)list->bool) (R:A->A->bool)
             ((lis:num->(A)list) ((SUC:num->num) (n:num)))
             ((lis:num->(A)list) (n:num)))
        ==> (!(n:num) (a:A).
                 (MEM:A->(A)list->bool) (a:A)
                 ((lis:num->(A)list) (n:num))
                 ==> ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                      (a:A))
        ==> (LENGTH:(A)list->num) ((lis:num->(A)list) 0) =
            (SUC:num->num) (n:num)
        ==> (F:bool) [13]
    proof
      let lis be num->(A)list;
      assume !(n:num).
                 (LEX:(A->A->bool)->(A)list->(A)list->bool)
                 (R:A->A->bool)
                 ((lis:num->(A)list) ((SUC:num->num) (n:num)))
                 ((lis:num->(A)list) (n:num)) [14];
      assume !(n:num) (a:A).
                 (MEM:A->(A)list->bool) (a:A)
                 ((lis:num->(A)list) (n:num))
                 ==> ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                      (a:A) [15];
      assume (LENGTH:(A)list->num) ((lis:num->(A)list) 0) =
             (SUC:num->num) (n:num) [16];
      (!(n':num).
           (LENGTH:(A)list->num) ((lis:num->(A)list) (n':num)) =
           (SUC:num->num) (n:num))
      ==> (F:bool) [17]
      proof
        assume !(n':num).
                   (LENGTH:(A)list->num) ((lis:num->(A)list) (n':num)) =
                   (SUC:num->num) (n:num) [18];
        !(n:num). ~((lis:num->(A)list) (n:num) = []) [19]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LEX_LENGTH_CHAIN; LENGTH; NOT_SUC]),12,15,14,18;
        !(m:num).
            ~((lis:num->(A)list) (m:num) = [])
            ==> (CONS:A->(A)list->(A)list)
                ((\(n:num).
                      (HD:(A)list->A) ((lis:num->(A)list) (n:num)))
                (m:num))
                ((\(n:num).
                      (TL:(A)list->(A)list)
                      ((lis:num->(A)list) (n:num)))
                (m:num)) =
                (lis:num->(A)list) (m:num) [20]
        proof
          let m be num;
          ((((==>) :bool->bool->bool)
            (((~) :bool->bool)
             ((((=) :(A)list->(A)list->bool) (NIL :(A)list))
              (NIL :(A)list))))
           ((((=) :(A)list->(A)list->bool)
             (((CONS :A->(A)list->(A)list)
               ((HD :(A)list->A) (NIL :(A)list)))
              ((TL :(A)list->(A)list) (NIL :(A)list)))) (NIL :(A)list))) [21]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REWRITE_TAC [HD; TL]),12,15,14,18;
          !(h:A) (t:(A)list).
              (~((t:(A)list) = [])
               ==> (CONS:A->(A)list->(A)list)
                   ((HD:(A)list->A) (t:(A)list))
                   ((TL:(A)list->(A)list) (t:(A)list)) =
                   (t:(A)list))
              ==> ~((CONS:A->(A)list->(A)list) (h:A) (t:(A)list) = [])
              ==> (CONS:A->(A)list->(A)list)
                  ((HD:(A)list->A)
                  ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list)))
                  ((TL:(A)list->(A)list)
                  ((CONS:A->(A)list->(A)list) (h:A) (t:(A)list))) =
                  (CONS:A->(A)list->(A)list) (h:A) (t:(A)list) [22]
          proof
            let h be A;
            let t be (A)list;
            assume ~((t:(A)list) = [])
                   ==> (CONS:A->(A)list->(A)list)
                       ((HD:(A)list->A) (t:(A)list))
                       ((TL:(A)list->(A)list) (t:(A)list)) =
                       (t:(A)list) [23];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [HD; TL]),12,15,14,18,23;
          !(l:(A)list).
              ~((l:(A)list) = [])
              ==> (CONS:A->(A)list->(A)list)
                  ((HD:(A)list->A) (l:(A)list))
                  ((TL:(A)list->(A)list) (l:(A)list)) =
                  (l:(A)list) [24]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (LIST_INDUCT_TAC),12,15,14,18,21,22;
          ~((lis:num->(A)list) (m:num) = [])
          ==> (CONS:A->(A)list->(A)list)
              ((HD:(A)list->A) ((lis:num->(A)list) (m:num)))
              ((TL:(A)list->(A)list) ((lis:num->(A)list) (m:num))) =
              (lis:num->(A)list) (m:num) [25]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "(lis:num->(A)list) m"), (parse_term "l:(A)list"))),12,15,14,18,24;
        qed
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [])),12,15,14,18,25;
        !(n:num).
            ~((lis:num->(A)list) (n:num) = [])
            ==> (CONS:A->(A)list->(A)list)
                ((\(n:num).
                      (HD:(A)list->A) ((lis:num->(A)list) (n:num)))
                (n:num))
                ((\(n:num).
                      (TL:(A)list->(A)list)
                      ((lis:num->(A)list) (n:num)))
                (n:num)) =
                (lis:num->(A)list) (n:num) [26]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "m:num"))),12,15,14,18,20;
        (!(n:num). ~((lis:num->(A)list) (n:num) = []))
        ==> (!(n:num).
                 (CONS:A->(A)list->(A)list)
                 ((\(n:num).
                       (HD:(A)list->A) ((lis:num->(A)list) (n:num)))
                 (n:num))
                 ((\(n:num).
                       (TL:(A)list->(A)list)
                       ((lis:num->(A)list) (n:num)))
                 (n:num)) =
                 (lis:num->(A)list) (n:num)) [27]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_FORALL)),12,15,14,18,26;
        !(n:num).
            (CONS:A->(A)list->(A)list)
            ((\(n:num). (HD:(A)list->A) ((lis:num->(A)list) (n:num)))
            (n:num))
            ((\(n:num).
                  (TL:(A)list->(A)list) ((lis:num->(A)list) (n:num)))
            (n:num)) =
            (lis:num->(A)list) (n:num) [28]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!n:num. ~(lis n :(A)list = [])") MP_TAC)),12,15,14,18,19,27;
        ?(tl:num->(A)list).
            !(n:num).
                (CONS:A->(A)list->(A)list)
                ((\(n:num).
                      (HD:(A)list->A) ((lis:num->(A)list) (n:num)))
                (n:num))
                ((tl:num->(A)list) (n:num)) =
                (lis:num->(A)list) (n:num) [29]
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\n:num. TL(lis n):A list"))),12,15,14,18,28;
        ?(hd:num->A) (tl:num->(A)list).
            !(n:num).
                (CONS:A->(A)list->(A)list) ((hd:num->A) (n:num))
                ((tl:num->(A)list) (n:num)) =
                (lis:num->(A)list) (n:num) [30]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\n:num. HD(lis n):A")),12,15,14,18,29;
        !(hd:num->A) (tl:num->(A)list).
            (!(n':num).
                 (LENGTH:(A)list->num)
                 ((CONS:A->(A)list->(A)list) ((hd:num->A) (n':num))
                 ((tl:num->(A)list) (n':num))) =
                 (SUC:num->num) (n:num))
            ==> (!(n:num).
                     (LEX:(A->A->bool)->(A)list->(A)list->bool)
                     (R:A->A->bool)
                     ((CONS:A->(A)list->(A)list)
                      ((hd:num->A) ((SUC:num->num) (n:num)))
                     ((tl:num->(A)list) ((SUC:num->num) (n:num))))
                     ((CONS:A->(A)list->(A)list) ((hd:num->A) (n:num))
                     ((tl:num->(A)list) (n:num))))
            ==> (!(n:num) (a:A).
                     (MEM:A->(A)list->bool) (a:A)
                     ((CONS:A->(A)list->(A)list) ((hd:num->A) (n:num))
                     ((tl:num->(A)list) (n:num)))
                     ==> ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                          (a:A))
            ==> (F:bool) [31]
        proof
          let hd be num->A;
          let tl be num->(A)list;
          assume !(n':num).
                     (LENGTH:(A)list->num)
                     ((CONS:A->(A)list->(A)list) ((hd:num->A) (n':num))
                     ((tl:num->(A)list) (n':num))) =
                     (SUC:num->num) (n:num) [32];
          assume !(n:num).
                     (LEX:(A->A->bool)->(A)list->(A)list->bool)
                     (R:A->A->bool)
                     ((CONS:A->(A)list->(A)list)
                      ((hd:num->A) ((SUC:num->num) (n:num)))
                     ((tl:num->(A)list) ((SUC:num->num) (n:num))))
                     ((CONS:A->(A)list->(A)list) ((hd:num->A) (n:num))
                     ((tl:num->(A)list) (n:num))) [33];
          assume !(n:num) (a:A).
                     (MEM:A->(A)list->bool) (a:A)
                     ((CONS:A->(A)list->(A)list) ((hd:num->A) (n:num))
                     ((tl:num->(A)list) (n:num)))
                     ==> ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                          (a:A) [34];
          (!(n:num) (a:A).
               (MEM:A->(A)list->bool) (a:A) ((tl:num->(A)list) (n:num))
               ==> ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (a:A))
          ==> (!(n:num).
                   ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                    ((hd:num->A) (n:num)))
          ==> (F:bool) [35]
          proof
            assume !(n:num) (a:A).
                       (MEM:A->(A)list->bool) (a:A)
                       ((tl:num->(A)list) (n:num))
                       ==> ~(NONWF:(A->A->bool)->A->bool)
                            (R:A->A->bool)
                            (a:A) [36];
            assume !(n:num).
                       ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                        ((hd:num->A) (n:num)) [37];
            (!(m:num).
                 (LENGTH:(A)list->num) ((tl:num->(A)list) (m:num)) =
                 (n:num))
            ==> ~(!(n:num).
                      if (R:A->A->bool)
                         ((hd:num->A) ((SUC:num->num) (n:num)))
                         ((hd:num->A) (n:num))
                      then (LENGTH:(A)list->num)
                           ((tl:num->(A)list) ((SUC:num->num) (n:num))) =
                           (LENGTH:(A)list->num)
                           ((tl:num->(A)list) (n:num))
                      else (hd:num->A) ((SUC:num->num) (n:num)) =
                           (hd:num->A) (n:num) /\
                           (LEX:(A->A->bool)->(A)list->(A)list->bool)
                           (R:A->A->bool)
                           ((tl:num->(A)list) ((SUC:num->num) (n:num)))
                           ((tl:num->(A)list) (n:num))) [38]
            proof
              assume !(m:num).
                         (LENGTH:(A)list->num)
                         ((tl:num->(A)list) (m:num)) =
                         (n:num) [39];
              !(h:A).
                  (hd:num->A) 0 = (h:A)
                  ==> (!(tl:num->(A)list).
                           (!(m:num).
                                (LENGTH:(A)list->num)
                                ((tl:num->(A)list) (m:num)) =
                                (n:num)) /\
                           (!(n:num) (a:A).
                                (MEM:A->(A)list->bool) (a:A)
                                ((tl:num->(A)list) (n:num))
                                ==> ~(NONWF:(A->A->bool)->A->bool)
                                     (R:A->A->bool)
                                     (a:A))
                           ==> ~(!(n:num).
                                     (R:A->A->bool)
                                     ((hd:num->A)
                                     ((SUC:num->num) (n:num)))
                                     ((hd:num->A) (n:num)) \/
                                     ~(R:A->A->bool)
                                      ((hd:num->A)
                                      ((SUC:num->num) (n:num)))
                                      ((hd:num->A) (n:num)) /\
                                     (hd:num->A)
                                     ((SUC:num->num) (n:num)) =
                                     (hd:num->A) (n:num) /\
                                     (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                     (R:A->A->bool)
                                     ((tl:num->(A)list)
                                     ((SUC:num->num) (n:num)))
                                     ((tl:num->(A)list) (n:num)))) [40]
              proof
                let h be A;
                assume (hd:num->A) 0 = (h:A) [41];
                ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (h:A) [42]
                  by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),12,37,41;
                !(h:A).
                    ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (h:A) /\
                    (!(b:A).
                         (R:A->A->bool) (b:A) (h:A)
                         ==> (!(hd:num->A).
                                  (hd:num->A) 0 = (b:A)
                                  ==> (!(n:num).
                                           ~(NONWF:(A->A->bool)->A->bool)
                                            (R:A->A->bool)
                                            ((hd:num->A) (n:num)))
                                  ==> (!(tl:num->(A)list).
                                           (!(m:num).
                                                (LENGTH:(A)list->num)
                                                ((tl:num->(A)list)
                                                (m:num)) =
                                                (n:num)) /\
                                           (!(n:num) 
                                                (a:A).
                                                (MEM:A->(A)list->bool)
                                                (a:A)
                                                ((tl:num->(A)list)
                                                (n:num))
                                                ==> ~
                                                (NONWF:(A->A->bool)->A->bool)
                                                (R:A->A->bool)
                                                (a:A))
                                           ==> ~(!(n:num).
                                                   (R:A->A->bool)
                                                   (
                                                   (hd:num->A)
                                                   (
                                                   (SUC:num->num)
                                                   (n:num)))
                                                   (
                                                   (hd:num->A)
                                                   (n:num)) \/
                                                   ~
                                                   (R:A->A->bool)
                                                   (
                                                   (hd:num->A)
                                                   (
                                                   (SUC:num->num)
                                                   (n:num)))
                                                   (
                                                   (hd:num->A)
                                                   (n:num)) /\
                                                   (hd:num->A)
                                                   (
                                                   (SUC:num->num)
                                                   (n:num)) =
                                                   (hd:num->A) (n:num) /\
                                                   (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                                   (R:A->A->bool)
                                                   (
                                                   (tl:num->(A)list)
                                                   (
                                                   (SUC:num->num)
                                                   (n:num)))
                                                   (
                                                   (tl:num->(A)list)
                                                   (n:num))))))
                    ==> (!(hd:num->A).
                             (hd:num->A) 0 = (h:A)
                             ==> (!(n:num).
                                      ~(NONWF:(A->A->bool)->A->bool)
                                       (R:A->A->bool)
                                       ((hd:num->A) (n:num)))
                             ==> (!(tl:num->(A)list).
                                      (!(m:num).
                                           (LENGTH:(A)list->num)
                                           ((tl:num->(A)list) (m:num)) =
                                           (n:num)) /\
                                      (!(n:num) (a:A).
                                           (MEM:A->(A)list->bool) (a:A)
                                           ((tl:num->(A)list) (n:num))
                                           ==> ~(NONWF:(A->A->bool)->A->bool)
                                                (R:A->A->bool)
                                                (a:A))
                                      ==> ~(!(n:num).
                                                (R:A->A->bool)
                                                ((hd:num->A)
                                                ((SUC:num->num)
                                                (n:num)))
                                                ((hd:num->A) (n:num)) \/
                                                ~(R:A->A->bool)
                                                 ((hd:num->A)
                                                 ((SUC:num->num)
                                                 (n:num)))
                                                 ((hd:num->A) (n:num)) /\
                                                (hd:num->A)
                                                ((SUC:num->num)
                                                (n:num)) =
                                                (hd:num->A) (n:num) /\
                                                (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                                (R:A->A->bool)
                                                ((tl:num->(A)list)
                                                ((SUC:num->num)
                                                (n:num)))
                                                ((tl:num->(A)list)
                                                (n:num))))) [43]
                proof
                  let h be A;
                  (!(b:A).
                       (R:A->A->bool) (b:A) (h:A)
                       ==> (!(hd:num->A).
                                (hd:num->A) 0 = (b:A)
                                ==> (!(n:num).
                                         ~(NONWF:(A->A->bool)->A->bool)
                                          (R:A->A->bool)
                                          ((hd:num->A) (n:num)))
                                ==> (!(tl:num->(A)list).
                                         (!(m:num).
                                              (LENGTH:(A)list->num)
                                              ((tl:num->(A)list)
                                              (m:num)) =
                                              (n:num)) /\
                                         (!(n:num) (a:A).
                                              (MEM:A->(A)list->bool)
                                              (a:A)
                                              ((tl:num->(A)list)
                                              (n:num))
                                              ==> ~(NONWF:(A->A->bool)->A->bool)
                                                   (R:A->A->bool)
                                                   (a:A))
                                         ==> ~(!(n:num).
                                                   (R:A->A->bool)
                                                   ((hd:num->A)
                                                   ((SUC:num->num)
                                                   (n:num)))
                                                   ((hd:num->A)
                                                   (n:num)) \/
                                                   ~(R:A->A->bool)
                                                    ((hd:num->A)
                                                    ((SUC:num->num)
                                                    (n:num)))
                                                    ((hd:num->A)
                                                    (n:num)) /\
                                                   (hd:num->A)
                                                   ((SUC:num->num)
                                                   (n:num)) =
                                                   (hd:num->A) (n:num) /\
                                                   (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                                   (R:A->A->bool)
                                                   ((tl:num->(A)list)
                                                   ((SUC:num->num)
                                                   (n:num)))
                                                   ((tl:num->(A)list)
                                                   (n:num))))))
                  ==> ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                       (h:A)
                  ==> (!(hd:num->A).
                           (hd:num->A) 0 = (h:A)
                           ==> (!(n:num).
                                    ~(NONWF:(A->A->bool)->A->bool)
                                     (R:A->A->bool)
                                     ((hd:num->A) (n:num)))
                           ==> (!(tl:num->(A)list).
                                    (!(m:num).
                                         (LENGTH:(A)list->num)
                                         ((tl:num->(A)list) (m:num)) =
                                         (n:num)) /\
                                    (!(n:num) (a:A).
                                         (MEM:A->(A)list->bool) (a:A)
                                         ((tl:num->(A)list) (n:num))
                                         ==> ~(NONWF:(A->A->bool)->A->bool)
                                              (R:A->A->bool)
                                              (a:A))
                                    ==> ~(!(n:num).
                                              (R:A->A->bool)
                                              ((hd:num->A)
                                              ((SUC:num->num) (n:num)))
                                              ((hd:num->A) (n:num)) \/
                                              ~(R:A->A->bool)
                                               ((hd:num->A)
                                               ((SUC:num->num) (n:num)))
                                               ((hd:num->A) (n:num)) /\
                                              (hd:num->A)
                                              ((SUC:num->num) (n:num)) =
                                              (hd:num->A) (n:num) /\
                                              (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                              (R:A->A->bool)
                                              ((tl:num->(A)list)
                                              ((SUC:num->num) (n:num)))
                                              ((tl:num->(A)list)
                                              (n:num))))) [44]
                  proof
                    assume !(b:A).
                               (R:A->A->bool) (b:A) (h:A)
                               ==> (!(hd:num->A).
                                        (hd:num->A) 0 = (b:A)
                                        ==> (!(n:num).
                                                 ~(NONWF:(A->A->bool)->A->bool)
                                                  (R:A->A->bool)
                                                  ((hd:num->A) (n:num)))
                                        ==> (!(tl:num->(A)list).
                                                 (!(m:num).
                                                      (LENGTH:(A)list->num)
                                                      ((tl:num->(A)list)
                                                      (m:num)) =
                                                      (n:num)) /\
                                                 (!(n:num) (a:A).
                                                      (MEM:A->(A)list->bool)
                                                      (a:A)
                                                      ((tl:num->(A)list)
                                                      (n:num))
                                                      ==> ~(NONWF:(A->A->bool)->A->bool)
                                                           (R:A->A->bool)
                                                           (a:A))
                                                 ==> ~(!(n:num).
                                                           (R:A->A->bool)
                                                           ((hd:num->A)
                                                           ((SUC:num->num)
                                                           (n:num)))
                                                           ((hd:num->A)
                                                           (n:num)) \/
                                                           ~(R:A->A->bool)
                                                            ((hd:num->A)
                                                            ((SUC:num->num)
                                                            (n:num)))
                                                            ((hd:num->A)
                                                            (n:num)) /\
                                                           (hd:num->A)
                                                           ((SUC:num->num)
                                                           (n:num)) =
                                                           (hd:num->A)
                                                           (n:num) /\
                                                           (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                                           (R:A->A->bool)
                                                           ((tl:num->(A)list)
                                                           ((SUC:num->num)
                                                           (n:num)))
                                                           ((tl:num->(A)list)
                                                           (n:num))))) [45];
                    assume ~(NONWF:(A->A->bool)->A->bool)
                            (R:A->A->bool)
                            (h:A) [46];
                    (!(lis:num->(A)list).
                         (LENGTH:(A)list->num) ((lis:num->(A)list) 0) =
                         (n:num)
                         ==> ~((!(n:num) (a:A).
                                    (MEM:A->(A)list->bool) (a:A)
                                    ((lis:num->(A)list) (n:num))
                                    ==> ~(NONWF:(A->A->bool)->A->bool)
                                         (R:A->A->bool)
                                         (a:A)) /\
                               (!(n:num).
                                    (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                    (R:A->A->bool)
                                    ((lis:num->(A)list)
                                    ((SUC:num->num) (n:num)))
                                    ((lis:num->(A)list) (n:num)))))
                    ==> ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                         (h:A)
                    ==> (!(b:A).
                             (R:A->A->bool) (b:A) (h:A)
                             ==> (!(hd:num->A).
                                      (hd:num->A) 0 = (b:A)
                                      ==> (!(n:num).
                                               ~(NONWF:(A->A->bool)->A->bool)
                                                (R:A->A->bool)
                                                ((hd:num->A) (n:num)))
                                      ==> (!(tl:num->(A)list).
                                               (!(m:num).
                                                    (LENGTH:(A)list->num)
                                                    ((tl:num->(A)list)
                                                    (m:num)) =
                                                    (n:num)) /\
                                               (!(n:num) 
                                                    (a:A).
                                                    (MEM:A->(A)list->bool)
                                                    (a:A)
                                                    ((tl:num->(A)list)
                                                    (n:num))
                                                    ==> ~
                                                    (NONWF:(A->A->bool)->A->bool)
                                                    (R:A->A->bool)
                                                    (a:A))
                                               ==> ~(!(n:num).
                                                       (R:A->A->bool)
                                                       (
                                                       (hd:num->A)
                                                       (
                                                       (SUC:num->num)
                                                       (n:num)))
                                                       (
                                                       (hd:num->A)
                                                       (n:num)) \/
                                                       ~
                                                       (R:A->A->bool)
                                                       (
                                                       (hd:num->A)
                                                       (
                                                       (SUC:num->num)
                                                       (n:num)))
                                                       (
                                                       (hd:num->A)
                                                       (n:num)) /\
                                                       (hd:num->A)
                                                       (
                                                       (SUC:num->num)
                                                       (n:num)) =
                                                       (hd:num->A)
                                                       (n:num) /\
                                                       (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                                       (R:A->A->bool)
                                                       (
                                                       (tl:num->(A)list)
                                                       (
                                                       (SUC:num->num)
                                                       (n:num)))
                                                       (
                                                       (tl:num->(A)list)
                                                       (n:num))))))
                    ==> (!(hd:num->A).
                             (hd:num->A) 0 = (h:A)
                             ==> (!(n:num).
                                      ~(NONWF:(A->A->bool)->A->bool)
                                       (R:A->A->bool)
                                       ((hd:num->A) (n:num)))
                             ==> (!(tl:num->(A)list).
                                      (!(m:num).
                                           (LENGTH:(A)list->num)
                                           ((tl:num->(A)list) (m:num)) =
                                           (n:num)) /\
                                      (!(n:num) (a:A).
                                           (MEM:A->(A)list->bool) (a:A)
                                           ((tl:num->(A)list) (n:num))
                                           ==> ~(NONWF:(A->A->bool)->A->bool)
                                                (R:A->A->bool)
                                                (a:A))
                                      ==> ~(!(n:num).
                                                (R:A->A->bool)
                                                ((hd:num->A)
                                                ((SUC:num->num)
                                                (n:num)))
                                                ((hd:num->A) (n:num)) \/
                                                ~(R:A->A->bool)
                                                 ((hd:num->A)
                                                 ((SUC:num->num)
                                                 (n:num)))
                                                 ((hd:num->A) (n:num)) /\
                                                (hd:num->A)
                                                ((SUC:num->num)
                                                (n:num)) =
                                                (hd:num->A) (n:num) /\
                                                (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                                (R:A->A->bool)
                                                ((tl:num->(A)list)
                                                ((SUC:num->num)
                                                (n:num)))
                                                ((tl:num->(A)list)
                                                (n:num))))) [47]
                    proof
                      assume !(lis:num->(A)list).
                                 (LENGTH:(A)list->num)
                                 ((lis:num->(A)list) 0) =
                                 (n:num)
                                 ==> ~((!(n:num) (a:A).
                                            (MEM:A->(A)list->bool)
                                            (a:A)
                                            ((lis:num->(A)list)
                                            (n:num))
                                            ==> ~(NONWF:(A->A->bool)->A->bool)
                                                 (R:A->A->bool)
                                                 (a:A)) /\
                                       (!(n:num).
                                            (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                            (R:A->A->bool)
                                            ((lis:num->(A)list)
                                            ((SUC:num->num) (n:num)))
                                            ((lis:num->(A)list)
                                            (n:num)))) [48];
                      assume ~(NONWF:(A->A->bool)->A->bool)
                              (R:A->A->bool)
                              (h:A) [49];
                      assume !(b:A).
                                 (R:A->A->bool) (b:A) (h:A)
                                 ==> (!(hd:num->A).
                                          (hd:num->A) 0 = (b:A)
                                          ==> (!(n:num).
                                                   ~(NONWF:(A->A->bool)->A->bool)
                                                    (R:A->A->bool)
                                                    ((hd:num->A)
                                                    (n:num)))
                                          ==> (!(tl:num->(A)list).
                                                   (!(m:num).
                                                        (LENGTH:(A)list->num)
                                                        ((tl:num->(A)list)
                                                        (m:num)) =
                                                        (n:num)) /\
                                                   (!(n:num) (a:A).
                                                        (MEM:A->(A)list->bool)
                                                        (a:A)
                                                        ((tl:num->(A)list)
                                                        (n:num))
                                                        ==> ~(NONWF:(A->A->bool)->A->bool)
                                                             (R:A->A->bool)
                                                             (a:A))
                                                   ==> ~(!(n:num).
                                                             (R:A->A->bool)
                                                             ((hd:num->A)
                                                             ((SUC:num->num)
                                                             (n:num)))
                                                             ((hd:num->A)
                                                             (n:num)) \/
                                                             ~(R:A->A->bool)
                                                              ((hd:num->A)
                                                              ((SUC:num->num)
                                                              (n:num)))
                                                              ((hd:num->A)
                                                              (n:num)) /\
                                                             (hd:num->A)
                                                             ((SUC:num->num)
                                                             (n:num)) =
                                                             (hd:num->A)
                                                             (n:num) /\
                                                             (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                                             (R:A->A->bool)
                                                             ((tl:num->(A)list)
                                                             ((SUC:num->num)
                                                             (n:num)))
                                                             ((tl:num->(A)list)
                                                             (n:num))))) [50];
                      !(hd:num->A).
                          (hd:num->A) 0 = (h:A)
                          ==> (!(n:num).
                                   ~(NONWF:(A->A->bool)->A->bool)
                                    (R:A->A->bool)
                                    ((hd:num->A) (n:num)))
                          ==> (!(tl:num->(A)list).
                                   (!(m:num).
                                        (LENGTH:(A)list->num)
                                        ((tl:num->(A)list) (m:num)) =
                                        (n:num)) /\
                                   (!(n:num) (a:A).
                                        (MEM:A->(A)list->bool) (a:A)
                                        ((tl:num->(A)list) (n:num))
                                        ==> ~(NONWF:(A->A->bool)->A->bool)
                                             (R:A->A->bool)
                                             (a:A))
                                   ==> ~(!(n:num).
                                             (R:A->A->bool)
                                             ((hd:num->A)
                                             ((SUC:num->num) (n:num)))
                                             ((hd:num->A) (n:num)) \/
                                             ~(R:A->A->bool)
                                              ((hd:num->A)
                                              ((SUC:num->num) (n:num)))
                                              ((hd:num->A) (n:num)) /\
                                             (hd:num->A)
                                             ((SUC:num->num) (n:num)) =
                                             (hd:num->A) (n:num) /\
                                             (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                             (R:A->A->bool)
                                             ((tl:num->(A)list)
                                             ((SUC:num->num) (n:num)))
                                             ((tl:num->(A)list)
                                             (n:num)))) [51]
                      proof
                        let hd be num->A;
                        !(tl:num->(A)list).
                            (!(n:num).
                                 (R:A->A->bool)
                                 ((hd:num->A) ((SUC:num->num) (n:num)))
                                 ((hd:num->A) (n:num)) \/
                                 ~(R:A->A->bool)
                                  ((hd:num->A)
                                  ((SUC:num->num) (n:num)))
                                  ((hd:num->A) (n:num)) /\
                                 (hd:num->A) ((SUC:num->num) (n:num)) =
                                 (hd:num->A) (n:num) /\
                                 (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                 (R:A->A->bool)
                                 ((tl:num->(A)list)
                                 ((SUC:num->num) (n:num)))
                                 ((tl:num->(A)list) (n:num)))
                            ==> (!(n:num) (a:A).
                                     (MEM:A->(A)list->bool) (a:A)
                                     ((tl:num->(A)list) (n:num))
                                     ==> ~(NONWF:(A->A->bool)->A->bool)
                                          (R:A->A->bool)
                                          (a:A))
                            ==> (!(m:num).
                                     (LENGTH:(A)list->num)
                                     ((tl:num->(A)list) (m:num)) =
                                     (n:num))
                            ==> (!(n:num).
                                     ~(NONWF:(A->A->bool)->A->bool)
                                      (R:A->A->bool)
                                      ((hd:num->A) (n:num)))
                            ==> (hd:num->A) 0 = (h:A)
                            ==> (F:bool) [52]
                        proof
                          let tl be num->(A)list;
                          assume !(n:num).
                                     (R:A->A->bool)
                                     ((hd:num->A)
                                     ((SUC:num->num) (n:num)))
                                     ((hd:num->A) (n:num)) \/
                                     ~(R:A->A->bool)
                                      ((hd:num->A)
                                      ((SUC:num->num) (n:num)))
                                      ((hd:num->A) (n:num)) /\
                                     (hd:num->A)
                                     ((SUC:num->num) (n:num)) =
                                     (hd:num->A) (n:num) /\
                                     (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                     (R:A->A->bool)
                                     ((tl:num->(A)list)
                                     ((SUC:num->num) (n:num)))
                                     ((tl:num->(A)list) (n:num)) [53];
                          assume !(n:num) (a:A).
                                     (MEM:A->(A)list->bool) (a:A)
                                     ((tl:num->(A)list) (n:num))
                                     ==> ~(NONWF:(A->A->bool)->A->bool)
                                          (R:A->A->bool)
                                          (a:A) [54];
                          assume !(m:num).
                                     (LENGTH:(A)list->num)
                                     ((tl:num->(A)list) (m:num)) =
                                     (n:num) [55];
                          assume !(n:num).
                                     ~(NONWF:(A->A->bool)->A->bool)
                                      (R:A->A->bool)
                                      ((hd:num->A) (n:num)) [56];
                          assume (hd:num->A) 0 = (h:A) [57];
                          ?(m:num).
                              (R:A->A->bool)
                              ((hd:num->A) ((SUC:num->num) (m:num)))
                              ((hd:num->A) (m:num)) [58]
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),50,49,48,57,56,55,54,53;
                          !(p:num).
                              (!(m':num).
                                   (m':num) < (p:num)
                                   ==> ~(R:A->A->bool)
                                        ((hd:num->A)
                                        ((SUC:num->num) (m':num)))
                                        ((hd:num->A) (m':num)))
                              ==> (R:A->A->bool)
                                  ((hd:num->A)
                                  ((SUC:num->num) (p:num)))
                                  ((hd:num->A) (p:num))
                              ==> (F:bool) [59]
                          proof
                            let p be num;
                            assume !(m':num).
                                       (m':num) < (p:num)
                                       ==> ~(R:A->A->bool)
                                            ((hd:num->A)
                                            ((SUC:num->num) (m':num)))
                                            ((hd:num->A) (m':num)) [60];
                            assume (R:A->A->bool)
                                   ((hd:num->A)
                                   ((SUC:num->num) (p:num)))
                                   ((hd:num->A) (p:num)) [61];
                            0 <= (p:num) ==> (hd:num->A) 0 = (h:A) [62]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),49,48,57,56,55,54,53,61,60;
                            !(n':num).
                                ((n':num) <= (p:num)
                                 ==> (hd:num->A) (n':num) = (h:A))
                                ==> (SUC:num->num) (n':num) <= (p:num)
                                ==> (hd:num->A)
                                    ((SUC:num->num) (n':num)) =
                                    (h:A) [63]
                            proof
                              let n' be num;
                              assume (n':num) <= (p:num)
                                     ==> (hd:num->A) (n':num) = (h:A) [64];
                              (n':num) < (p:num)
                              ==> (hd:num->A) ((SUC:num->num) (n':num)) =
                                  (h:A) [65]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LT_IMP_LE]),49,48,57,56,55,54,53,61,60,64;
                              (SUC:num->num) (n':num) <= (p:num)
                              ==> (hd:num->A) ((SUC:num->num) (n':num)) =
                                  (h:A) [66]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_SUC_LT]),49,48,57,56,55,54,53,61,60,64,65;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),49,48,57,56,55,54,53,61,60,64,66;
                            !(n:num).
                                (n:num) <= (p:num)
                                ==> (hd:num->A) (n:num) = (h:A) [67]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),49,48,57,56,55,54,53,61,60,62,63;
                            (R:A->A->bool)
                            ((hd:num->A) ((SUC:num->num) (p:num)))
                            (h:A) [68] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "!n. n <= p ==> (hd n :A = h)")
  (fun th -> ASM_MESON_TAC [th; LE_REFL])),49,48,57,56,55,54,53,61,60,67;
                            !(m:num).
                                (R:A->A->bool)
                                ((hd:num->A)
                                ((SUC:num->num)
                                ((SUC:num->num) ((p:num) + (m:num)))))
                                ((hd:num->A)
                                ((SUC:num->num) ((p:num) + (m:num)))) \/
                                ~(R:A->A->bool)
                                 ((hd:num->A)
                                 ((SUC:num->num)
                                 ((SUC:num->num) ((p:num) + (m:num)))))
                                 ((hd:num->A)
                                 ((SUC:num->num) ((p:num) + (m:num)))) /\
                                (hd:num->A)
                                ((SUC:num->num)
                                ((SUC:num->num) ((p:num) + (m:num)))) =
                                (hd:num->A)
                                ((SUC:num->num) ((p:num) + (m:num))) /\
                                (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                (R:A->A->bool)
                                ((tl:num->(A)list)
                                ((SUC:num->num) (p:num) +
                                 (SUC:num->num) (m:num)))
                                ((tl:num->(A)list)
                                ((SUC:num->num) (p:num) + (m:num))) [69]
                            proof
                              let m be num;
                              (R:A->A->bool)
                              ((hd:num->A)
                              ((SUC:num->num)
                              ((SUC:num->num) ((p:num) + (m:num)))))
                              ((hd:num->A)
                              ((SUC:num->num) ((p:num) + (m:num)))) \/
                              ~(R:A->A->bool)
                               ((hd:num->A)
                               ((SUC:num->num)
                               ((SUC:num->num) ((p:num) + (m:num)))))
                               ((hd:num->A)
                               ((SUC:num->num) ((p:num) + (m:num)))) /\
                              (hd:num->A)
                              ((SUC:num->num)
                              ((SUC:num->num) ((p:num) + (m:num)))) =
                              (hd:num->A)
                              ((SUC:num->num) ((p:num) + (m:num))) /\
                              (LEX:(A->A->bool)->(A)list->(A)list->bool)
                              (R:A->A->bool)
                              ((tl:num->(A)list)
                              ((SUC:num->num)
                              ((SUC:num->num) ((p:num) + (m:num)))))
                              ((tl:num->(A)list)
                              ((SUC:num->num) ((p:num) + (m:num))))
                              ==> (R:A->A->bool)
                                  ((hd:num->A)
                                  ((SUC:num->num)
                                  ((SUC:num->num) ((p:num) + (m:num)))))
                                  ((hd:num->A)
                                  ((SUC:num->num) ((p:num) + (m:num)))) \/
                                  ~(R:A->A->bool)
                                   ((hd:num->A)
                                   ((SUC:num->num)
                                   ((SUC:num->num) ((p:num) + (m:num)))))
                                   ((hd:num->A)
                                   ((SUC:num->num) ((p:num) + (m:num)))) /\
                                  (hd:num->A)
                                  ((SUC:num->num)
                                  ((SUC:num->num) ((p:num) + (m:num)))) =
                                  (hd:num->A)
                                  ((SUC:num->num) ((p:num) + (m:num))) /\
                                  (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                  (R:A->A->bool)
                                  ((tl:num->(A)list)
                                  ((SUC:num->num) (p:num) +
                                   (SUC:num->num) (m:num)))
                                  ((tl:num->(A)list)
                                  ((SUC:num->num) (p:num) + (m:num))) [70]
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ADD_CLAUSES]),49,48,57,56,55,54,53,61,60;
                            qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (check ((o) is_disj concl)))
     (SPEC (parse_term "SUC(p + m)")))),49,48,57,56,55,54,53,61,60,70;
                            !(n:num).
                                (R:A->A->bool)
                                ((hd:num->A)
                                ((SUC:num->num)
                                ((SUC:num->num) ((p:num) + (n:num)))))
                                ((hd:num->A)
                                ((SUC:num->num) ((p:num) + (n:num)))) \/
                                ~(R:A->A->bool)
                                 ((hd:num->A)
                                 ((SUC:num->num)
                                 ((SUC:num->num) ((p:num) + (n:num)))))
                                 ((hd:num->A)
                                 ((SUC:num->num) ((p:num) + (n:num)))) /\
                                (hd:num->A)
                                ((SUC:num->num)
                                ((SUC:num->num) ((p:num) + (n:num)))) =
                                (hd:num->A)
                                ((SUC:num->num) ((p:num) + (n:num))) /\
                                (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                (R:A->A->bool)
                                ((tl:num->(A)list)
                                ((SUC:num->num) (p:num) +
                                 (SUC:num->num) (n:num)))
                                ((tl:num->(A)list)
                                ((SUC:num->num) (p:num) + (n:num))) [71]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "m:num")),49,48,57,56,55,54,53,61,60,69;
                            ((!(m:num).
                                  (LENGTH:(A)list->num)
                                  ((\(n:num).
                                        (tl:num->(A)list)
                                        ((SUC:num->num) (p:num) +
                                         (n:num)))
                                  (m:num)) =
                                  (n:num)) /\
                             (!(n:num) (a:A).
                                  (MEM:A->(A)list->bool) (a:A)
                                  ((\(n:num).
                                        (tl:num->(A)list)
                                        ((SUC:num->num) (p:num) +
                                         (n:num)))
                                  (n:num))
                                  ==> ~(NONWF:(A->A->bool)->A->bool)
                                       (R:A->A->bool)
                                       (a:A))
                             ==> ~(!(n:num).
                                       (R:A->A->bool)
                                       ((hd:num->A)
                                       ((SUC:num->num)
                                       ((SUC:num->num)
                                       ((p:num) + (n:num)))))
                                       ((hd:num->A)
                                       ((SUC:num->num)
                                       ((p:num) + (n:num)))) \/
                                       ~(R:A->A->bool)
                                        ((hd:num->A)
                                        ((SUC:num->num)
                                        ((SUC:num->num)
                                        ((p:num) + (n:num)))))
                                        ((hd:num->A)
                                        ((SUC:num->num)
                                        ((p:num) + (n:num)))) /\
                                       (hd:num->A)
                                       ((SUC:num->num)
                                       ((SUC:num->num)
                                       ((p:num) + (n:num)))) =
                                       (hd:num->A)
                                       ((SUC:num->num)
                                       ((p:num) + (n:num))) /\
                                       (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                       (R:A->A->bool)
                                       ((\(n:num).
                                             (tl:num->(A)list)
                                             ((SUC:num->num) (p:num) +
                                              (n:num)))
                                       ((SUC:num->num) (n:num)))
                                       ((\(n:num).
                                             (tl:num->(A)list)
                                             ((SUC:num->num) (p:num) +
                                              (n:num)))
                                       (n:num))))
                            ==> (F:bool) [72]
                              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),49,48,57,56,55,54,53,61,60,71;
                            ~(!(tl:num->(A)list).
                                  (!(m:num).
                                       (LENGTH:(A)list->num)
                                       ((tl:num->(A)list) (m:num)) =
                                       (n:num)) /\
                                  (!(n:num) (a:A).
                                       (MEM:A->(A)list->bool) (a:A)
                                       ((tl:num->(A)list) (n:num))
                                       ==> ~(NONWF:(A->A->bool)->A->bool)
                                            (R:A->A->bool)
                                            (a:A))
                                  ==> ~(!(n:num).
                                            (R:A->A->bool)
                                            ((hd:num->A)
                                            ((SUC:num->num)
                                            ((SUC:num->num)
                                            ((p:num) + (n:num)))))
                                            ((hd:num->A)
                                            ((SUC:num->num)
                                            ((p:num) + (n:num)))) \/
                                            ~(R:A->A->bool)
                                             ((hd:num->A)
                                             ((SUC:num->num)
                                             ((SUC:num->num)
                                             ((p:num) + (n:num)))))
                                             ((hd:num->A)
                                             ((SUC:num->num)
                                             ((p:num) + (n:num)))) /\
                                            (hd:num->A)
                                            ((SUC:num->num)
                                            ((SUC:num->num)
                                            ((p:num) + (n:num)))) =
                                            (hd:num->A)
                                            ((SUC:num->num)
                                            ((p:num) + (n:num))) /\
                                            (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                            (R:A->A->bool)
                                            ((tl:num->(A)list)
                                            ((SUC:num->num) (n:num)))
                                            ((tl:num->(A)list) (n:num)))) [73]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "\\n. tl(SUC p + n):A list")))),49,48,57,56,55,54,53,61,60,72;
                            ((\(n:num).
                                  (hd:num->A)
                                  ((SUC:num->num) (p:num) + (n:num)))
                             0 =
                             (hd:num->A) ((SUC:num->num) (p:num))
                             ==> (!(n:num).
                                      ~(NONWF:(A->A->bool)->A->bool)
                                       (R:A->A->bool)
                                       ((\(n:num).
                                             (hd:num->A)
                                             ((SUC:num->num) (p:num) +
                                              (n:num)))
                                       (n:num)))
                             ==> (!(tl:num->(A)list).
                                      (!(m:num).
                                           (LENGTH:(A)list->num)
                                           ((tl:num->(A)list) (m:num)) =
                                           (n:num)) /\
                                      (!(n:num) (a:A).
                                           (MEM:A->(A)list->bool) (a:A)
                                           ((tl:num->(A)list) (n:num))
                                           ==> ~(NONWF:(A->A->bool)->A->bool)
                                                (R:A->A->bool)
                                                (a:A))
                                      ==> ~(!(n:num).
                                                (R:A->A->bool)
                                                ((\(n:num).
                                                      (hd:num->A)
                                                      ((SUC:num->num)
                                                       (p:num) +
                                                       (n:num)))
                                                ((SUC:num->num)
                                                (n:num)))
                                                ((\(n:num).
                                                      (hd:num->A)
                                                      ((SUC:num->num)
                                                       (p:num) +
                                                       (n:num)))
                                                (n:num)) \/
                                                ~(R:A->A->bool)
                                                 ((\(n:num).
                                                       (hd:num->A)
                                                       ((SUC:num->num)
                                                        (p:num) +
                                                        (n:num)))
                                                 ((SUC:num->num)
                                                 (n:num)))
                                                 ((\(n:num).
                                                       (hd:num->A)
                                                       ((SUC:num->num)
                                                        (p:num) +
                                                        (n:num)))
                                                 (n:num)) /\
                                                (\(n:num).
                                                     (hd:num->A)
                                                     ((SUC:num->num)
                                                      (p:num) +
                                                      (n:num)))
                                                ((SUC:num->num)
                                                (n:num)) =
                                                (\(n:num).
                                                     (hd:num->A)
                                                     ((SUC:num->num)
                                                      (p:num) +
                                                      (n:num)))
                                                (n:num) /\
                                                (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                                (R:A->A->bool)
                                                ((tl:num->(A)list)
                                                ((SUC:num->num)
                                                (n:num)))
                                                ((tl:num->(A)list)
                                                (n:num)))))
                            ==> (F:bool) [74]
                              by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [ADD_CLAUSES; NOT_IMP])),49,48,57,56,55,54,53,61,60,73;
                            (!(hd':num->A).
                                 (hd':num->A) 0 =
                                 (hd:num->A) ((SUC:num->num) (p:num))
                                 ==> (!(n:num).
                                          ~(NONWF:(A->A->bool)->A->bool)
                                           (R:A->A->bool)
                                           ((hd':num->A) (n:num)))
                                 ==> (!(tl:num->(A)list).
                                          (!(m:num).
                                               (LENGTH:(A)list->num)
                                               ((tl:num->(A)list)
                                               (m:num)) =
                                               (n:num)) /\
                                          (!(n:num) (a:A).
                                               (MEM:A->(A)list->bool)
                                               (a:A)
                                               ((tl:num->(A)list)
                                               (n:num))
                                               ==> ~(NONWF:(A->A->bool)->A->bool)
                                                    (R:A->A->bool)
                                                    (a:A))
                                          ==> ~(!(n:num).
                                                    (R:A->A->bool)
                                                    ((hd':num->A)
                                                    ((SUC:num->num)
                                                    (n:num)))
                                                    ((hd':num->A)
                                                    (n:num)) \/
                                                    ~(R:A->A->bool)
                                                     ((hd':num->A)
                                                     ((SUC:num->num)
                                                     (n:num)))
                                                     ((hd':num->A)
                                                     (n:num)) /\
                                                    (hd':num->A)
                                                    ((SUC:num->num)
                                                    (n:num)) =
                                                    (hd':num->A)
                                                    (n:num) /\
                                                    (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                                    (R:A->A->bool)
                                                    ((tl:num->(A)list)
                                                    ((SUC:num->num)
                                                    (n:num)))
                                                    ((tl:num->(A)list)
                                                    (n:num)))))
                            ==> (F:bool) [75]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "\\n. hd(SUC p + n):A")))),49,48,57,56,55,54,53,61,60,74;
                            ((R:A->A->bool)
                             ((hd:num->A) ((SUC:num->num) (p:num)))
                             (h:A)
                             ==> (!(hd':num->A).
                                      (hd':num->A) 0 =
                                      (hd:num->A)
                                      ((SUC:num->num) (p:num))
                                      ==> (!(n:num).
                                               ~(NONWF:(A->A->bool)->A->bool)
                                                (R:A->A->bool)
                                                ((hd':num->A) (n:num)))
                                      ==> (!(tl:num->(A)list).
                                               (!(m:num).
                                                    (LENGTH:(A)list->num)
                                                    ((tl:num->(A)list)
                                                    (m:num)) =
                                                    (n:num)) /\
                                               (!(n:num) (a:A).
                                                    (MEM:A->(A)list->bool)
                                                    (a:A)
                                                    ((tl:num->(A)list)
                                                    (n:num))
                                                    ==> ~(NONWF:(A->A->bool)->A->bool)
                                                         (R:A->A->bool)
                                                         (a:A))
                                               ==> ~(!(n:num).
                                                         (R:A->A->bool)
                                                         ((hd':num->A)
                                                         ((SUC:num->num)
                                                         (n:num)))
                                                         ((hd':num->A)
                                                         (n:num)) \/
                                                         ~(R:A->A->bool)
                                                          ((hd':num->A)
                                                          ((SUC:num->num)
                                                          (n:num)))
                                                          ((hd':num->A)
                                                          (n:num)) /\
                                                         (hd':num->A)
                                                         ((SUC:num->num)
                                                         (n:num)) =
                                                         (hd':num->A)
                                                         (n:num) /\
                                                         (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                                         (R:A->A->bool)
                                                         ((tl:num->(A)list)
                                                         ((SUC:num->num)
                                                         (n:num)))
                                                         ((tl:num->(A)list)
                                                         (n:num))))))
                            ==> (F:bool) [76]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ANTS_TAC),49,48,57,56,55,54,53,61,60,68,75;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "(hd:num->A) (SUC p)")))),50,49,48,57,56,55,54,53,61,60,76;
                          (?(m:num).
                               (R:A->A->bool)
                               ((hd:num->A) ((SUC:num->num) (m:num)))
                               ((hd:num->A) (m:num)) /\
                               (!(m':num).
                                    (m':num) < (m:num)
                                    ==> ~(R:A->A->bool)
                                         ((hd:num->A)
                                         ((SUC:num->num) (m':num)))
                                         ((hd:num->A) (m':num))))
                          ==> (F:bool) [77]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "p:num") STRIP_ASSUME_TAC)),50,49,48,57,56,55,54,53,59;
                          (?(m:num).
                               (R:A->A->bool)
                               ((hd:num->A) ((SUC:num->num) (m:num)))
                               ((hd:num->A) (m:num)))
                          ==> (F:bool) [78]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [num_WOP]),50,49,48,57,56,55,54,53,77;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?m. R (hd(SUC m):A) (hd m)") MP_TAC),50,49,48,57,56,55,54,53,58,78;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),50,49,48,52;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "hd:num->A")),50,49,48,51;
                    (!(b:A).
                         (R:A->A->bool) (b:A) (h:A)
                         ==> (!(hd:num->A).
                                  (hd:num->A) 0 = (b:A)
                                  ==> (!(n:num).
                                           ~(NONWF:(A->A->bool)->A->bool)
                                            (R:A->A->bool)
                                            ((hd:num->A) (n:num)))
                                  ==> (!(tl:num->(A)list).
                                           (!(m:num).
                                                (LENGTH:(A)list->num)
                                                ((tl:num->(A)list)
                                                (m:num)) =
                                                (n:num)) /\
                                           (!(n:num) (a:A).
                                                (MEM:A->(A)list->bool)
                                                (a:A)
                                                ((tl:num->(A)list)
                                                (n:num))
                                                ==> ~(NONWF:(A->A->bool)->A->bool)
                                                     (R:A->A->bool)
                                                     (a:A))
                                           ==> ~(!(n:num).
                                                     (R:A->A->bool)
                                                     ((hd:num->A)
                                                     ((SUC:num->num)
                                                     (n:num)))
                                                     ((hd:num->A)
                                                     (n:num)) \/
                                                     ~(R:A->A->bool)
                                                      ((hd:num->A)
                                                      ((SUC:num->num)
                                                      (n:num)))
                                                      ((hd:num->A)
                                                      (n:num)) /\
                                                     (hd:num->A)
                                                     ((SUC:num->num)
                                                     (n:num)) =
                                                     (hd:num->A)
                                                     (n:num) /\
                                                     (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                                     (R:A->A->bool)
                                                     ((tl:num->(A)list)
                                                     ((SUC:num->num)
                                                     (n:num)))
                                                     ((tl:num->(A)list)
                                                     (n:num)))))) /\
                    ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (h:A) /\
                    (!(lis:num->(A)list).
                         (LENGTH:(A)list->num) ((lis:num->(A)list) 0) =
                         (n:num)
                         ==> ~((!(n:num) (a:A).
                                    (MEM:A->(A)list->bool) (a:A)
                                    ((lis:num->(A)list) (n:num))
                                    ==> ~(NONWF:(A->A->bool)->A->bool)
                                         (R:A->A->bool)
                                         (a:A)) /\
                               (!(n:num).
                                    (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                    (R:A->A->bool)
                                    ((lis:num->(A)list)
                                    ((SUC:num->num) (n:num)))
                                    ((lis:num->(A)list) (n:num)))))
                    ==> (!(hd:num->A).
                             (hd:num->A) 0 = (h:A)
                             ==> (!(n:num).
                                      ~(NONWF:(A->A->bool)->A->bool)
                                       (R:A->A->bool)
                                       ((hd:num->A) (n:num)))
                             ==> (!(tl:num->(A)list).
                                      (!(m:num).
                                           (LENGTH:(A)list->num)
                                           ((tl:num->(A)list) (m:num)) =
                                           (n:num)) /\
                                      (!(n:num) (a:A).
                                           (MEM:A->(A)list->bool) (a:A)
                                           ((tl:num->(A)list) (n:num))
                                           ==> ~(NONWF:(A->A->bool)->A->bool)
                                                (R:A->A->bool)
                                                (a:A))
                                      ==> ~(!(n:num).
                                                (R:A->A->bool)
                                                ((hd:num->A)
                                                ((SUC:num->num)
                                                (n:num)))
                                                ((hd:num->A) (n:num)) \/
                                                ~(R:A->A->bool)
                                                 ((hd:num->A)
                                                 ((SUC:num->num)
                                                 (n:num)))
                                                 ((hd:num->A) (n:num)) /\
                                                (hd:num->A)
                                                ((SUC:num->num)
                                                (n:num)) =
                                                (hd:num->A) (n:num) /\
                                                (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                                (R:A->A->bool)
                                                ((tl:num->(A)list)
                                                ((SUC:num->num)
                                                (n:num)))
                                                ((tl:num->(A)list)
                                                (n:num))))) [79]
                      by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),47;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM_LIST ((o) MP_TAC (end_itlist CONJ))),12,46,45,79;
                qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),12,44;
                !(a:A).
                    ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (a:A) /\
                    (!(b:A).
                         (R:A->A->bool) (b:A) (a:A)
                         ==> (!(hd:num->A).
                                  (hd:num->A) 0 = (b:A)
                                  ==> (!(n:num).
                                           ~(NONWF:(A->A->bool)->A->bool)
                                            (R:A->A->bool)
                                            ((hd:num->A) (n:num)))
                                  ==> (!(tl:num->(A)list).
                                           (!(m:num).
                                                (LENGTH:(A)list->num)
                                                ((tl:num->(A)list)
                                                (m:num)) =
                                                (n:num)) /\
                                           (!(n:num) 
                                                (a:A).
                                                (MEM:A->(A)list->bool)
                                                (a:A)
                                                ((tl:num->(A)list)
                                                (n:num))
                                                ==> ~
                                                (NONWF:(A->A->bool)->A->bool)
                                                (R:A->A->bool)
                                                (a:A))
                                           ==> ~(!(n:num).
                                                   (R:A->A->bool)
                                                   (
                                                   (hd:num->A)
                                                   (
                                                   (SUC:num->num)
                                                   (n:num)))
                                                   (
                                                   (hd:num->A)
                                                   (n:num)) \/
                                                   ~
                                                   (R:A->A->bool)
                                                   (
                                                   (hd:num->A)
                                                   (
                                                   (SUC:num->num)
                                                   (n:num)))
                                                   (
                                                   (hd:num->A)
                                                   (n:num)) /\
                                                   (hd:num->A)
                                                   (
                                                   (SUC:num->num)
                                                   (n:num)) =
                                                   (hd:num->A) (n:num) /\
                                                   (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                                   (R:A->A->bool)
                                                   (
                                                   (tl:num->(A)list)
                                                   (
                                                   (SUC:num->num)
                                                   (n:num)))
                                                   (
                                                   (tl:num->(A)list)
                                                   (n:num))))))
                    ==> (!(hd:num->A).
                             (hd:num->A) 0 = (a:A)
                             ==> (!(n:num).
                                      ~(NONWF:(A->A->bool)->A->bool)
                                       (R:A->A->bool)
                                       ((hd:num->A) (n:num)))
                             ==> (!(tl:num->(A)list).
                                      (!(m:num).
                                           (LENGTH:(A)list->num)
                                           ((tl:num->(A)list) (m:num)) =
                                           (n:num)) /\
                                      (!(n:num) (a:A).
                                           (MEM:A->(A)list->bool) (a:A)
                                           ((tl:num->(A)list) (n:num))
                                           ==> ~(NONWF:(A->A->bool)->A->bool)
                                                (R:A->A->bool)
                                                (a:A))
                                      ==> ~(!(n:num).
                                                (R:A->A->bool)
                                                ((hd:num->A)
                                                ((SUC:num->num)
                                                (n:num)))
                                                ((hd:num->A) (n:num)) \/
                                                ~(R:A->A->bool)
                                                 ((hd:num->A)
                                                 ((SUC:num->num)
                                                 (n:num)))
                                                 ((hd:num->A) (n:num)) /\
                                                (hd:num->A)
                                                ((SUC:num->num)
                                                (n:num)) =
                                                (hd:num->A) (n:num) /\
                                                (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                                (R:A->A->bool)
                                                ((tl:num->(A)list)
                                                ((SUC:num->num)
                                                (n:num)))
                                                ((tl:num->(A)list)
                                                (n:num))))) [80]
                  by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "h:A")),12,43;
                !(h:A).
                    ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (h:A)
                    ==> (!(hd:num->A).
                             (hd:num->A) 0 = (h:A)
                             ==> (!(n:num).
                                      ~(NONWF:(A->A->bool)->A->bool)
                                       (R:A->A->bool)
                                       ((hd:num->A) (n:num)))
                             ==> (!(tl:num->(A)list).
                                      (!(m:num).
                                           (LENGTH:(A)list->num)
                                           ((tl:num->(A)list) (m:num)) =
                                           (n:num)) /\
                                      (!(n:num) (a:A).
                                           (MEM:A->(A)list->bool) (a:A)
                                           ((tl:num->(A)list) (n:num))
                                           ==> ~(NONWF:(A->A->bool)->A->bool)
                                                (R:A->A->bool)
                                                (a:A))
                                      ==> ~(!(n:num).
                                                (R:A->A->bool)
                                                ((hd:num->A)
                                                ((SUC:num->num)
                                                (n:num)))
                                                ((hd:num->A) (n:num)) \/
                                                ~(R:A->A->bool)
                                                 ((hd:num->A)
                                                 ((SUC:num->num)
                                                 (n:num)))
                                                 ((hd:num->A) (n:num)) /\
                                                (hd:num->A)
                                                ((SUC:num->num)
                                                (n:num)) =
                                                (hd:num->A) (n:num) /\
                                                (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                                (R:A->A->bool)
                                                ((tl:num->(A)list)
                                                ((SUC:num->num)
                                                (n:num)))
                                                ((tl:num->(A)list)
                                                (n:num))))) [81]
                  by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC NONWF_INDUCT),12,80;
                !(h:A) (hd:num->A).
                    ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (h:A)
                    ==> (hd:num->A) 0 = (h:A)
                    ==> (!(n:num).
                             ~(NONWF:(A->A->bool)->A->bool)
                              (R:A->A->bool)
                              ((hd:num->A) (n:num)))
                    ==> (!(tl:num->(A)list).
                             (!(m:num).
                                  (LENGTH:(A)list->num)
                                  ((tl:num->(A)list) (m:num)) =
                                  (n:num)) /\
                             (!(n:num) (a:A).
                                  (MEM:A->(A)list->bool) (a:A)
                                  ((tl:num->(A)list) (n:num))
                                  ==> ~(NONWF:(A->A->bool)->A->bool)
                                       (R:A->A->bool)
                                       (a:A))
                             ==> ~(!(n:num).
                                       (R:A->A->bool)
                                       ((hd:num->A)
                                       ((SUC:num->num) (n:num)))
                                       ((hd:num->A) (n:num)) \/
                                       ~(R:A->A->bool)
                                        ((hd:num->A)
                                        ((SUC:num->num) (n:num)))
                                        ((hd:num->A) (n:num)) /\
                                       (hd:num->A)
                                       ((SUC:num->num) (n:num)) =
                                       (hd:num->A) (n:num) /\
                                       (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                       (R:A->A->bool)
                                       ((tl:num->(A)list)
                                       ((SUC:num->num) (n:num)))
                                       ((tl:num->(A)list) (n:num)))) [82]
                  by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),12,81;
                !(hd:num->A).
                    ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (h:A)
                    ==> (hd:num->A) 0 = (h:A)
                    ==> (!(n:num).
                             ~(NONWF:(A->A->bool)->A->bool)
                              (R:A->A->bool)
                              ((hd:num->A) (n:num)))
                    ==> (!(tl:num->(A)list).
                             (!(m:num).
                                  (LENGTH:(A)list->num)
                                  ((tl:num->(A)list) (m:num)) =
                                  (n:num)) /\
                             (!(n:num) (a:A).
                                  (MEM:A->(A)list->bool) (a:A)
                                  ((tl:num->(A)list) (n:num))
                                  ==> ~(NONWF:(A->A->bool)->A->bool)
                                       (R:A->A->bool)
                                       (a:A))
                             ==> ~(!(n:num).
                                       (R:A->A->bool)
                                       ((hd:num->A)
                                       ((SUC:num->num) (n:num)))
                                       ((hd:num->A) (n:num)) \/
                                       ~(R:A->A->bool)
                                        ((hd:num->A)
                                        ((SUC:num->num) (n:num)))
                                        ((hd:num->A) (n:num)) /\
                                       (hd:num->A)
                                       ((SUC:num->num) (n:num)) =
                                       (hd:num->A) (n:num) /\
                                       (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                       (R:A->A->bool)
                                       ((tl:num->(A)list)
                                       ((SUC:num->num) (n:num)))
                                       ((tl:num->(A)list) (n:num)))) [83]
                  by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "h:A"), (parse_term "h:A"))),12,82;
                ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (h:A)
                ==> (hd:num->A) 0 = (h:A)
                ==> (!(n:num).
                         ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                          ((hd:num->A) (n:num)))
                ==> (!(tl:num->(A)list).
                         (!(m:num).
                              (LENGTH:(A)list->num)
                              ((tl:num->(A)list) (m:num)) =
                              (n:num)) /\
                         (!(n:num) (a:A).
                              (MEM:A->(A)list->bool) (a:A)
                              ((tl:num->(A)list) (n:num))
                              ==> ~(NONWF:(A->A->bool)->A->bool)
                                   (R:A->A->bool)
                                   (a:A))
                         ==> ~(!(n:num).
                                   (R:A->A->bool)
                                   ((hd:num->A)
                                   ((SUC:num->num) (n:num)))
                                   ((hd:num->A) (n:num)) \/
                                   ~(R:A->A->bool)
                                    ((hd:num->A)
                                    ((SUC:num->num) (n:num)))
                                    ((hd:num->A) (n:num)) /\
                                   (hd:num->A) ((SUC:num->num) (n:num)) =
                                   (hd:num->A) (n:num) /\
                                   (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                   (R:A->A->bool)
                                   ((tl:num->(A)list)
                                   ((SUC:num->num) (n:num)))
                                   ((tl:num->(A)list) (n:num)))) [84]
                  by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "hd:num->A"), (parse_term "hd:num->A"))),12,83;
                ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (h:A)
                ==> (!(tl:num->(A)list).
                         (!(m:num).
                              (LENGTH:(A)list->num)
                              ((tl:num->(A)list) (m:num)) =
                              (n:num)) /\
                         (!(n:num) (a:A).
                              (MEM:A->(A)list->bool) (a:A)
                              ((tl:num->(A)list) (n:num))
                              ==> ~(NONWF:(A->A->bool)->A->bool)
                                   (R:A->A->bool)
                                   (a:A))
                         ==> ~(!(n:num).
                                   (R:A->A->bool)
                                   ((hd:num->A)
                                   ((SUC:num->num) (n:num)))
                                   ((hd:num->A) (n:num)) \/
                                   ~(R:A->A->bool)
                                    ((hd:num->A)
                                    ((SUC:num->num) (n:num)))
                                    ((hd:num->A) (n:num)) /\
                                   (hd:num->A) ((SUC:num->num) (n:num)) =
                                   (hd:num->A) (n:num) /\
                                   (LEX:(A->A->bool)->(A)list->(A)list->bool)
                                   (R:A->A->bool)
                                   ((tl:num->(A)list)
                                   ((SUC:num->num) (n:num)))
                                   ((tl:num->(A)list) (n:num)))) [85]
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN
  (fun th ->
     then_
       (then_ (UNDISCH_TAC (parse_term "!n:num. ~NONWF R (hd n :A)"))
          (UNDISCH_TAC (parse_term "hd 0 :A = h"))) (MP_TAC th))),12,37,41,84;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (SUBGOAL_THEN (parse_term "~(NONWF(R) (h:A))") MP_TAC),12,37,41,42,85;
              !(tl:num->(A)list).
                  (!(m:num).
                       (LENGTH:(A)list->num)
                       ((tl:num->(A)list) (m:num)) =
                       (n:num)) /\
                  (!(n:num) (a:A).
                       (MEM:A->(A)list->bool) (a:A)
                       ((tl:num->(A)list) (n:num))
                       ==> ~(NONWF:(A->A->bool)->A->bool)
                            (R:A->A->bool)
                            (a:A))
                  ==> ~(!(n:num).
                            (R:A->A->bool)
                            ((hd:num->A) ((SUC:num->num) (n:num)))
                            ((hd:num->A) (n:num)) \/
                            ~(R:A->A->bool)
                             ((hd:num->A) ((SUC:num->num) (n:num)))
                             ((hd:num->A) (n:num)) /\
                            (hd:num->A) ((SUC:num->num) (n:num)) =
                            (hd:num->A) (n:num) /\
                            (LEX:(A->A->bool)->(A)list->(A)list->bool)
                            (R:A->A->bool)
                            ((tl:num->(A)list)
                            ((SUC:num->num) (n:num)))
                            ((tl:num->(A)list) (n:num))) [86]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (ABBREV_TAC (parse_term "h:A = hd 0")),12,37,40;
              (!(m:num).
                   (LENGTH:(A)list->num) ((tl:num->(A)list) (m:num)) =
                   (n:num)) /\
              (!(n:num) (a:A).
                   (MEM:A->(A)list->bool) (a:A)
                   ((tl:num->(A)list) (n:num))
                   ==> ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                        (a:A))
              ==> ~(!(n:num).
                        (R:A->A->bool)
                        ((hd:num->A) ((SUC:num->num) (n:num)))
                        ((hd:num->A) (n:num)) \/
                        ~(R:A->A->bool)
                         ((hd:num->A) ((SUC:num->num) (n:num)))
                         ((hd:num->A) (n:num)) /\
                        (hd:num->A) ((SUC:num->num) (n:num)) =
                        (hd:num->A) (n:num) /\
                        (LEX:(A->A->bool)->(A)list->(A)list->bool)
                        (R:A->A->bool)
                        ((tl:num->(A)list) ((SUC:num->num) (n:num)))
                        ((tl:num->(A)list) (n:num))) [87]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (SPEC_TAC ((parse_term "tl:num->(A)list"), (parse_term "tl:num->(A)list"))),12,37,86;
              (!(m:num).
                   (LENGTH:(A)list->num) ((tl:num->(A)list) (m:num)) =
                   (n:num))
              ==> (!(n:num) (a:A).
                       (MEM:A->(A)list->bool) (a:A)
                       ((tl:num->(A)list) (n:num))
                       ==> ~(NONWF:(A->A->bool)->A->bool)
                            (R:A->A->bool)
                            (a:A))
              ==> ~(!(n:num).
                        (R:A->A->bool)
                        ((hd:num->A) ((SUC:num->num) (n:num)))
                        ((hd:num->A) (n:num)) \/
                        ~(R:A->A->bool)
                         ((hd:num->A) ((SUC:num->num) (n:num)))
                         ((hd:num->A) (n:num)) /\
                        (hd:num->A) ((SUC:num->num) (n:num)) =
                        (hd:num->A) (n:num) /\
                        (LEX:(A->A->bool)->(A)list->(A)list->bool)
                        (R:A->A->bool)
                        ((tl:num->(A)list) ((SUC:num->num) (n:num)))
                        ((tl:num->(A)list) (n:num))) [88]
                by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [IMP_IMP]),12,37,87;
              (!(n:num) (a:A).
                   (MEM:A->(A)list->bool) (a:A)
                   ((tl:num->(A)list) (n:num))
                   ==> ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                        (a:A))
              ==> ~(!(n:num).
                        (R:A->A->bool)
                        ((hd:num->A) ((SUC:num->num) (n:num)))
                        ((hd:num->A) (n:num)) \/
                        ~(R:A->A->bool)
                         ((hd:num->A) ((SUC:num->num) (n:num)))
                         ((hd:num->A) (n:num)) /\
                        (hd:num->A) ((SUC:num->num) (n:num)) =
                        (hd:num->A) (n:num) /\
                        (LEX:(A->A->bool)->(A)list->(A)list->bool)
                        (R:A->A->bool)
                        ((tl:num->(A)list) ((SUC:num->num) (n:num)))
                        ((tl:num->(A)list) (n:num))) [89]
                by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC (parse_term "!m. LENGTH ((tl:num->(A)list) m) = n")),12,37,39,88;
              ~(!(n:num).
                    (R:A->A->bool)
                    ((hd:num->A) ((SUC:num->num) (n:num)))
                    ((hd:num->A) (n:num)) \/
                    ~(R:A->A->bool)
                     ((hd:num->A) ((SUC:num->num) (n:num)))
                     ((hd:num->A) (n:num)) /\
                    (hd:num->A) ((SUC:num->num) (n:num)) =
                    (hd:num->A) (n:num) /\
                    (LEX:(A->A->bool)->(A)list->(A)list->bool)
                    (R:A->A->bool)
                    ((tl:num->(A)list) ((SUC:num->num) (n:num)))
                    ((tl:num->(A)list) (n:num))) [90]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!n:num a:A. MEM a (tl n) ==> ~NONWF R a")),12,37,36,39,89;
              ~(!(n:num).
                    if (R:A->A->bool)
                       ((hd:num->A) ((SUC:num->num) (n:num)))
                       ((hd:num->A) (n:num))
                    then (T:bool)
                    else (hd:num->A) ((SUC:num->num) (n:num)) =
                         (hd:num->A) (n:num) /\
                         (LEX:(A->A->bool)->(A)list->(A)list->bool)
                         (R:A->A->bool)
                         ((tl:num->(A)list) ((SUC:num->num) (n:num)))
                         ((tl:num->(A)list) (n:num))) [91]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [TAUT (parse_term "(if p then T else r) <=> p \\/ ~p /\\ r")]),12,37,36,39,90;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),12,37,36,39,91;
            (!(m:num).
                 (LENGTH:(A)list->num)
                 ((CONS:A->(A)list->(A)list) ((hd:num->A) (m:num))
                 ((tl:num->(A)list) (m:num))) =
                 (SUC:num->num) (n:num))
            ==> ~(!(n:num).
                      if (R:A->A->bool)
                         ((hd:num->A) ((SUC:num->num) (n:num)))
                         ((hd:num->A) (n:num))
                      then (LENGTH:(A)list->num)
                           ((tl:num->(A)list) ((SUC:num->num) (n:num))) =
                           (LENGTH:(A)list->num)
                           ((tl:num->(A)list) (n:num))
                      else (hd:num->A) ((SUC:num->num) (n:num)) =
                           (hd:num->A) (n:num) /\
                           (LEX:(A->A->bool)->(A)list->(A)list->bool)
                           (R:A->A->bool)
                           ((tl:num->(A)list) ((SUC:num->num) (n:num)))
                           ((tl:num->(A)list) (n:num))) [92]
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LENGTH; SUC_INJ]),12,37,36,38;
            ~(!(n:num).
                  if (R:A->A->bool)
                     ((hd:num->A) ((SUC:num->num) (n:num)))
                     ((hd:num->A) (n:num))
                  then (LENGTH:(A)list->num)
                       ((tl:num->(A)list) ((SUC:num->num) (n:num))) =
                       (LENGTH:(A)list->num)
                       ((tl:num->(A)list) (n:num))
                  else (hd:num->A) ((SUC:num->num) (n:num)) =
                       (hd:num->A) (n:num) /\
                       (LEX:(A->A->bool)->(A)list->(A)list->bool)
                       (R:A->A->bool)
                       ((tl:num->(A)list) ((SUC:num->num) (n:num)))
                       ((tl:num->(A)list) (n:num))) [93]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!m:num. LENGTH (CONS (hd m :A) (tl m)) = SUC n")),12,32,37,36,92;
            (!(n:num).
                 (LEX:(A->A->bool)->(A)list->(A)list->bool)
                 (R:A->A->bool)
                 ((CONS:A->(A)list->(A)list)
                  ((hd:num->A) ((SUC:num->num) (n:num)))
                 ((tl:num->(A)list) ((SUC:num->num) (n:num))))
                 ((CONS:A->(A)list->(A)list) ((hd:num->A) (n:num))
                 ((tl:num->(A)list) (n:num))))
            ==> (F:bool) [94]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [LEX]),12,32,37,36,93;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term
     "!n:num. LEX R (CONS (hd(SUC n):A) (tl(SUC n))) (CONS (hd n) (tl n))")),12,33,32,37,36,94;
          ~((!(n:num).
                 ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                  ((hd:num->A) (n:num))) /\
            (!(n:num) (a:A).
                 (MEM:A->(A)list->bool) (a:A)
                 ((tl:num->(A)list) (n:num))
                 ==> ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                      (a:A))) [95]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (STRIP_TAC),12,33,32,35;
          ~(!(n:num) (a:A).
                ((a:A) = (hd:num->A) (n:num)
                 ==> ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                      (a:A)) /\
                ((MEM:A->(A)list->bool) (a:A)
                 ((tl:num->(A)list) (n:num))
                 ==> ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                      (a:A))) [96]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [FORALL_AND_THM; LEFT_FORALL_IMP_THM; EXISTS_REFL]),12,33,32,95;
          (!(n:num) (a:A).
               (MEM:A->(A)list->bool) (a:A)
               ((CONS:A->(A)list->(A)list) ((hd:num->A) (n:num))
               ((tl:num->(A)list) (n:num)))
               ==> ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (a:A))
          ==> (F:bool) [97]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC
  [MEM; TAUT (parse_term "(a \\/ b ==> c) <=> (a ==> c) /\\ (b ==> c)")]),12,33,32,96;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "!n:num a:A. MEM a (CONS (hd n) (tl n)) ==> ~NONWF R a")),12,34,33,32,97;
        (?(hd:num->A) (tl:num->(A)list).
             !(n:num).
                 (CONS:A->(A)list->(A)list) ((hd:num->A) (n:num))
                 ((tl:num->(A)list) (n:num)) =
                 (lis:num->(A)list) (n:num))
        ==> (F:bool) [98]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN
  (REPEAT_TCL CHOOSE_THEN (fun th -> RULE_ASSUM_TAC (REWRITE_RULE [GSYM th])))),12,15,14,18,31;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?hd tl. !n:num. CONS (hd n :A) (tl n) = lis(n)")
  MP_TAC),12,15,14,18,30,98;
      (!(n:num).
           (LENGTH:(A)list->num) ((lis:num->(A)list) (n:num)) =
           (LENGTH:(A)list->num) ((lis:num->(A)list) 0))
      ==> (F:bool) [99]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST1_TAC),12,16,15,14,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP LEX_LENGTH_CHAIN))),12,16,15,14,99;
    !(lis:num->(A)list).
        (LENGTH:(A)list->num) ((lis:num->(A)list) 0) =
        (SUC:num->num) (n:num)
        ==> ~((!(n:num) (a:A).
                   (MEM:A->(A)list->bool) (a:A)
                   ((lis:num->(A)list) (n:num))
                   ==> ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool)
                        (a:A)) /\
              (!(n:num).
                   (LEX:(A->A->bool)->(A)list->(A)list->bool)
                   (R:A->A->bool)
                   ((lis:num->(A)list) ((SUC:num->num) (n:num)))
                   ((lis:num->(A)list) (n:num)))) [100]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),12,13;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),12,100;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),10,11;
|miz}));;

let WF_LEX_STRONG = Miz3_inline.prove
 (`!R lis. ~((!n a:A. MEM a (lis n) ==> ~(NONWF(R) a)) /\
             (!n. LEX(R) (lis(SUC n)) (lis n)))`,
  ("@binding:Logic/lpo.ml:276:4:WF_LEX_STRONG:0", {miz|!(R:A->A->bool) (lis:num->(A)list).
    ~((!(n:num) (a:A).
           (MEM:A->(A)list->bool) (a:A) ((lis:num->(A)list) (n:num))
           ==> ~(NONWF:(A->A->bool)->A->bool) (R:A->A->bool) (a:A)) /\
      (!(n:num).
           (LEX:(A->A->bool)->(A)list->(A)list->bool) (R:A->A->bool)
           ((lis:num->(A)list) ((SUC:num->num) (n:num)))
           ((lis:num->(A)list) (n:num)))) [1] by MESON_TAC [WF_LEX_STRONG_INDUCT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Ad-hoc but useful lemma.                                                  *)
(* ------------------------------------------------------------------------- *)

let LEX_RESTRICT = Miz3_inline.prove
 (`!P R l1 l2. LEX R l1 l2 /\
               (!a. MEM a l1 ==> P(a)) /\ (!a. MEM a l2 ==> P(a))
               ==> LEX (\x y. P(x) /\ P(y) /\ R x y) l1 l2`,
  ("@binding:Logic/lpo.ml:285:4:LEX_RESTRICT:0", {miz|!(P:?251335->bool) (R:?251335->?251335->bool) (l1:(?251335)list) 
    (l2:(?251335)list).
    (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
    (R:?251335->?251335->bool)
    (l1:(?251335)list)
    (l2:(?251335)list) /\
    (!(a:?251335).
         (MEM:?251335->(?251335)list->bool) (a:?251335)
         (l1:(?251335)list)
         ==> (P:?251335->bool) (a:?251335)) /\
    (!(a:?251335).
         (MEM:?251335->(?251335)list->bool) (a:?251335)
         (l2:(?251335)list)
         ==> (P:?251335->bool) (a:?251335))
    ==> (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
        (\(x:?251335) (y:?251335).
             (P:?251335->bool) (x:?251335) /\
             (P:?251335->bool) (y:?251335) /\
             (R:?251335->?251335->bool) (x:?251335) (y:?251335))
        (l1:(?251335)list)
        (l2:(?251335)list) [1]
proof
  let P be ?251335->bool;
  !(R:?251335->?251335->bool) (l1:(?251335)list) (l2:(?251335)list).
      (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
      (R:?251335->?251335->bool)
      (l1:(?251335)list)
      (l2:(?251335)list) /\
      (!(a:?251335).
           (MEM:?251335->(?251335)list->bool) (a:?251335)
           (l1:(?251335)list)
           ==> (P:?251335->bool) (a:?251335)) /\
      (!(a:?251335).
           (MEM:?251335->(?251335)list->bool) (a:?251335)
           (l2:(?251335)list)
           ==> (P:?251335->bool) (a:?251335))
      ==> (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
          (\(x:?251335) (y:?251335).
               (P:?251335->bool) (x:?251335) /\
               (P:?251335->bool) (y:?251335) /\
               (R:?251335->?251335->bool) (x:?251335) (y:?251335))
          (l1:(?251335)list)
          (l2:(?251335)list) [2]
  proof
    let R be ?251335->?251335->bool;
    (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
    (R:?251335->?251335->bool)
    []
    [] /\
    (!(a:?251335).
         (MEM:?251335->(?251335)list->bool) (a:?251335) []
         ==> (P:?251335->bool) (a:?251335)) /\
    (!(a:?251335).
         (MEM:?251335->(?251335)list->bool) (a:?251335) []
         ==> (P:?251335->bool) (a:?251335))
    ==> (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
        (\(x:?251335) (y:?251335).
             (P:?251335->bool) (x:?251335) /\
             (P:?251335->bool) (y:?251335) /\
             (R:?251335->?251335->bool) (x:?251335) (y:?251335))
        []
        [] [3] by REWRITE_TAC [LEX; MEM];
    !(h:?251335) (t:(?251335)list).
        ((LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
         (R:?251335->?251335->bool)
         []
         (t:(?251335)list) /\
         (!(a:?251335).
              (MEM:?251335->(?251335)list->bool) (a:?251335) []
              ==> (P:?251335->bool) (a:?251335)) /\
         (!(a:?251335).
              (MEM:?251335->(?251335)list->bool) (a:?251335)
              (t:(?251335)list)
              ==> (P:?251335->bool) (a:?251335))
         ==> (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
             (\(x:?251335) (y:?251335).
                  (P:?251335->bool) (x:?251335) /\
                  (P:?251335->bool) (y:?251335) /\
                  (R:?251335->?251335->bool) (x:?251335) (y:?251335))
             []
             (t:(?251335)list))
        ==> (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
            (R:?251335->?251335->bool)
            []
            ((CONS:?251335->(?251335)list->(?251335)list) (h:?251335)
            (t:(?251335)list)) /\
            (!(a:?251335).
                 (MEM:?251335->(?251335)list->bool) (a:?251335) []
                 ==> (P:?251335->bool) (a:?251335)) /\
            (!(a:?251335).
                 (MEM:?251335->(?251335)list->bool) (a:?251335)
                 ((CONS:?251335->(?251335)list->(?251335)list)
                  (h:?251335)
                 (t:(?251335)list))
                 ==> (P:?251335->bool) (a:?251335))
        ==> (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
            (\(x:?251335) (y:?251335).
                 (P:?251335->bool) (x:?251335) /\
                 (P:?251335->bool) (y:?251335) /\
                 (R:?251335->?251335->bool) (x:?251335) (y:?251335))
            []
            ((CONS:?251335->(?251335)list->(?251335)list) (h:?251335)
            (t:(?251335)list)) [4]
    proof
      let h be ?251335;
      let t be (?251335)list;
      assume (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
             (R:?251335->?251335->bool)
             []
             (t:(?251335)list) /\
             (!(a:?251335).
                  (MEM:?251335->(?251335)list->bool) (a:?251335) []
                  ==> (P:?251335->bool) (a:?251335)) /\
             (!(a:?251335).
                  (MEM:?251335->(?251335)list->bool) (a:?251335)
                  (t:(?251335)list)
                  ==> (P:?251335->bool) (a:?251335))
             ==> (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
                 (\(x:?251335) (y:?251335).
                      (P:?251335->bool) (x:?251335) /\
                      (P:?251335->bool) (y:?251335) /\
                      (R:?251335->?251335->bool) (x:?251335)
                      (y:?251335))
                 []
                 (t:(?251335)list) [5];
    qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LEX; MEM]),5;
    !(h:?251335) (t:(?251335)list).
        (!(l2:(?251335)list).
             (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
             (R:?251335->?251335->bool)
             (t:(?251335)list)
             (l2:(?251335)list) /\
             (!(a:?251335).
                  (MEM:?251335->(?251335)list->bool) (a:?251335)
                  (t:(?251335)list)
                  ==> (P:?251335->bool) (a:?251335)) /\
             (!(a:?251335).
                  (MEM:?251335->(?251335)list->bool) (a:?251335)
                  (l2:(?251335)list)
                  ==> (P:?251335->bool) (a:?251335))
             ==> (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
                 (\(x:?251335) (y:?251335).
                      (P:?251335->bool) (x:?251335) /\
                      (P:?251335->bool) (y:?251335) /\
                      (R:?251335->?251335->bool) (x:?251335)
                      (y:?251335))
                 (t:(?251335)list)
                 (l2:(?251335)list))
        ==> (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
            (R:?251335->?251335->bool)
            ((CONS:?251335->(?251335)list->(?251335)list) (h:?251335)
            (t:(?251335)list))
            [] /\
            (!(a:?251335).
                 (MEM:?251335->(?251335)list->bool) (a:?251335)
                 ((CONS:?251335->(?251335)list->(?251335)list)
                  (h:?251335)
                 (t:(?251335)list))
                 ==> (P:?251335->bool) (a:?251335)) /\
            (!(a:?251335).
                 (MEM:?251335->(?251335)list->bool) (a:?251335) []
                 ==> (P:?251335->bool) (a:?251335))
        ==> (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
            (\(x:?251335) (y:?251335).
                 (P:?251335->bool) (x:?251335) /\
                 (P:?251335->bool) (y:?251335) /\
                 (R:?251335->?251335->bool) (x:?251335) (y:?251335))
            ((CONS:?251335->(?251335)list->(?251335)list) (h:?251335)
            (t:(?251335)list))
            [] [6]
    proof
      let h be ?251335;
      let t be (?251335)list;
      assume !(l2:(?251335)list).
                 (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
                 (R:?251335->?251335->bool)
                 (t:(?251335)list)
                 (l2:(?251335)list) /\
                 (!(a:?251335).
                      (MEM:?251335->(?251335)list->bool) (a:?251335)
                      (t:(?251335)list)
                      ==> (P:?251335->bool) (a:?251335)) /\
                 (!(a:?251335).
                      (MEM:?251335->(?251335)list->bool) (a:?251335)
                      (l2:(?251335)list)
                      ==> (P:?251335->bool) (a:?251335))
                 ==> (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
                     (\(x:?251335) (y:?251335).
                          (P:?251335->bool) (x:?251335) /\
                          (P:?251335->bool) (y:?251335) /\
                          (R:?251335->?251335->bool) (x:?251335)
                          (y:?251335))
                     (t:(?251335)list)
                     (l2:(?251335)list) [7];
    qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LEX; MEM]),7;
    !(h:?251335) (h':?251335) (t:(?251335)list) (t':(?251335)list).
        ((LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
         (R:?251335->?251335->bool)
         ((CONS:?251335->(?251335)list->(?251335)list) (h:?251335)
         (t:(?251335)list))
         (t':(?251335)list) /\
         (!(a:?251335).
              (MEM:?251335->(?251335)list->bool) (a:?251335)
              ((CONS:?251335->(?251335)list->(?251335)list) (h:?251335)
              (t:(?251335)list))
              ==> (P:?251335->bool) (a:?251335)) /\
         (!(a:?251335).
              (MEM:?251335->(?251335)list->bool) (a:?251335)
              (t':(?251335)list)
              ==> (P:?251335->bool) (a:?251335))
         ==> (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
             (\(x:?251335) (y:?251335).
                  (P:?251335->bool) (x:?251335) /\
                  (P:?251335->bool) (y:?251335) /\
                  (R:?251335->?251335->bool) (x:?251335) (y:?251335))
             ((CONS:?251335->(?251335)list->(?251335)list) (h:?251335)
             (t:(?251335)list))
             (t':(?251335)list))
        ==> (!(l2:(?251335)list).
                 (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
                 (R:?251335->?251335->bool)
                 (t:(?251335)list)
                 (l2:(?251335)list) /\
                 (!(a:?251335).
                      (MEM:?251335->(?251335)list->bool) (a:?251335)
                      (t:(?251335)list)
                      ==> (P:?251335->bool) (a:?251335)) /\
                 (!(a:?251335).
                      (MEM:?251335->(?251335)list->bool) (a:?251335)
                      (l2:(?251335)list)
                      ==> (P:?251335->bool) (a:?251335))
                 ==> (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
                     (\(x:?251335) (y:?251335).
                          (P:?251335->bool) (x:?251335) /\
                          (P:?251335->bool) (y:?251335) /\
                          (R:?251335->?251335->bool) (x:?251335)
                          (y:?251335))
                     (t:(?251335)list)
                     (l2:(?251335)list))
        ==> (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
            (R:?251335->?251335->bool)
            ((CONS:?251335->(?251335)list->(?251335)list) (h:?251335)
            (t:(?251335)list))
            ((CONS:?251335->(?251335)list->(?251335)list) (h':?251335)
            (t':(?251335)list)) /\
            (!(a:?251335).
                 (MEM:?251335->(?251335)list->bool) (a:?251335)
                 ((CONS:?251335->(?251335)list->(?251335)list)
                  (h:?251335)
                 (t:(?251335)list))
                 ==> (P:?251335->bool) (a:?251335)) /\
            (!(a:?251335).
                 (MEM:?251335->(?251335)list->bool) (a:?251335)
                 ((CONS:?251335->(?251335)list->(?251335)list)
                  (h':?251335)
                 (t':(?251335)list))
                 ==> (P:?251335->bool) (a:?251335))
        ==> (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
            (\(x:?251335) (y:?251335).
                 (P:?251335->bool) (x:?251335) /\
                 (P:?251335->bool) (y:?251335) /\
                 (R:?251335->?251335->bool) (x:?251335) (y:?251335))
            ((CONS:?251335->(?251335)list->(?251335)list) (h:?251335)
            (t:(?251335)list))
            ((CONS:?251335->(?251335)list->(?251335)list) (h':?251335)
            (t':(?251335)list)) [8]
    proof
      let h h' be ?251335;
      let t t' be (?251335)list;
      assume (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
             (R:?251335->?251335->bool)
             ((CONS:?251335->(?251335)list->(?251335)list) (h:?251335)
             (t:(?251335)list))
             (t':(?251335)list) /\
             (!(a:?251335).
                  (MEM:?251335->(?251335)list->bool) (a:?251335)
                  ((CONS:?251335->(?251335)list->(?251335)list)
                   (h:?251335)
                  (t:(?251335)list))
                  ==> (P:?251335->bool) (a:?251335)) /\
             (!(a:?251335).
                  (MEM:?251335->(?251335)list->bool) (a:?251335)
                  (t':(?251335)list)
                  ==> (P:?251335->bool) (a:?251335))
             ==> (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
                 (\(x:?251335) (y:?251335).
                      (P:?251335->bool) (x:?251335) /\
                      (P:?251335->bool) (y:?251335) /\
                      (R:?251335->?251335->bool) (x:?251335)
                      (y:?251335))
                 ((CONS:?251335->(?251335)list->(?251335)list)
                  (h:?251335)
                 (t:(?251335)list))
                 (t':(?251335)list) [9];
      assume !(l2:(?251335)list).
                 (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
                 (R:?251335->?251335->bool)
                 (t:(?251335)list)
                 (l2:(?251335)list) /\
                 (!(a:?251335).
                      (MEM:?251335->(?251335)list->bool) (a:?251335)
                      (t:(?251335)list)
                      ==> (P:?251335->bool) (a:?251335)) /\
                 (!(a:?251335).
                      (MEM:?251335->(?251335)list->bool) (a:?251335)
                      (l2:(?251335)list)
                      ==> (P:?251335->bool) (a:?251335))
                 ==> (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
                     (\(x:?251335) (y:?251335).
                          (P:?251335->bool) (x:?251335) /\
                          (P:?251335->bool) (y:?251335) /\
                          (R:?251335->?251335->bool) (x:?251335)
                          (y:?251335))
                     (t:(?251335)list)
                     (l2:(?251335)list) [10];
      (P:?251335->bool) (h:?251335) /\ (P:?251335->bool) (h':?251335)
      ==> (R:?251335->?251335->bool) (h:?251335) (h':?251335)
      ==> (LENGTH:(?251335)list->num) (t:(?251335)list) =
          (LENGTH:(?251335)list->num) (t':(?251335)list) /\
          (!(a:?251335).
               (a:?251335) = (h:?251335) \/
               (MEM:?251335->(?251335)list->bool) (a:?251335)
               (t:(?251335)list)
               ==> (P:?251335->bool) (a:?251335)) /\
          (!(a:?251335).
               (a:?251335) = (h':?251335) \/
               (MEM:?251335->(?251335)list->bool) (a:?251335)
               (t':(?251335)list)
               ==> (P:?251335->bool) (a:?251335))
      ==> (LENGTH:(?251335)list->num) (t:(?251335)list) =
          (LENGTH:(?251335)list->num) (t':(?251335)list) [11]
      proof
        assume (P:?251335->bool) (h:?251335) /\
               (P:?251335->bool) (h':?251335) [12];
        assume (R:?251335->?251335->bool) (h:?251335) (h':?251335) [13];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC []),10,9,13,12;
      ~((P:?251335->bool) (h:?251335) /\
        (P:?251335->bool) (h':?251335))
      ==> (R:?251335->?251335->bool) (h:?251335) (h':?251335)
      ==> (LENGTH:(?251335)list->num) (t:(?251335)list) =
          (LENGTH:(?251335)list->num) (t':(?251335)list) /\
          (!(a:?251335).
               (a:?251335) = (h:?251335) \/
               (MEM:?251335->(?251335)list->bool) (a:?251335)
               (t:(?251335)list)
               ==> (P:?251335->bool) (a:?251335)) /\
          (!(a:?251335).
               (a:?251335) = (h':?251335) \/
               (MEM:?251335->(?251335)list->bool) (a:?251335)
               (t':(?251335)list)
               ==> (P:?251335->bool) (a:?251335))
      ==> (h:?251335) = (h':?251335) /\
          (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
          (\(x:?251335) (y:?251335).
               (P:?251335->bool) (x:?251335) /\
               (P:?251335->bool) (y:?251335) /\
               (R:?251335->?251335->bool) (x:?251335) (y:?251335))
          (t:(?251335)list)
          (t':(?251335)list) [14]
      proof
        assume ~((P:?251335->bool) (h:?251335) /\
                 (P:?251335->bool) (h':?251335)) [15];
        assume (R:?251335->?251335->bool) (h:?251335) (h':?251335) [16];
        (LENGTH:(?251335)list->num) (t:(?251335)list) =
        (LENGTH:(?251335)list->num) (t':(?251335)list) /\
        (!(a:?251335).
             (a:?251335) = (h:?251335) \/
             (MEM:?251335->(?251335)list->bool) (a:?251335)
             (t:(?251335)list)
             ==> (P:?251335->bool) (a:?251335)) /\
        (!(a:?251335).
             (a:?251335) = (h':?251335) \/
             (MEM:?251335->(?251335)list->bool) (a:?251335)
             (t':(?251335)list)
             ==> (P:?251335->bool) (a:?251335))
        ==> (h:?251335) = (h':?251335) /\
            (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
            (\(x:?251335) (y:?251335).
                 (P:?251335->bool) (x:?251335) /\
                 (P:?251335->bool) (y:?251335) /\
                 (R:?251335->?251335->bool) (x:?251335) (y:?251335))
            (t:(?251335)list)
            (t':(?251335)list) [17]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),10,9,16,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC []),10,9,16,15,17;
      ~(R:?251335->?251335->bool) (h:?251335) (h':?251335)
      ==> ((h:?251335) = (h':?251335) /\
           (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
           (R:?251335->?251335->bool)
           (t:(?251335)list)
           (t':(?251335)list)) /\
          (!(a:?251335).
               (a:?251335) = (h:?251335) \/
               (MEM:?251335->(?251335)list->bool) (a:?251335)
               (t:(?251335)list)
               ==> (P:?251335->bool) (a:?251335)) /\
          (!(a:?251335).
               (a:?251335) = (h':?251335) \/
               (MEM:?251335->(?251335)list->bool) (a:?251335)
               (t':(?251335)list)
               ==> (P:?251335->bool) (a:?251335))
      ==> (h:?251335) = (h':?251335) /\
          (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
          (\(x:?251335) (y:?251335).
               (P:?251335->bool) (x:?251335) /\
               (P:?251335->bool) (y:?251335) /\
               (R:?251335->?251335->bool) (x:?251335) (y:?251335))
          (t:(?251335)list)
          (t':(?251335)list) [18]
      proof
        assume ~(R:?251335->?251335->bool) (h:?251335) (h':?251335) [19];
      qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC []),10,9,19;
      (if (R:?251335->?251335->bool) (h:?251335) (h':?251335)
       then (LENGTH:(?251335)list->num) (t:(?251335)list) =
            (LENGTH:(?251335)list->num) (t':(?251335)list)
       else (h:?251335) = (h':?251335) /\
            (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
            (R:?251335->?251335->bool)
            (t:(?251335)list)
            (t':(?251335)list)) /\
      (!(a:?251335).
           (a:?251335) = (h:?251335) \/
           (MEM:?251335->(?251335)list->bool) (a:?251335)
           (t:(?251335)list)
           ==> (P:?251335->bool) (a:?251335)) /\
      (!(a:?251335).
           (a:?251335) = (h':?251335) \/
           (MEM:?251335->(?251335)list->bool) (a:?251335)
           (t':(?251335)list)
           ==> (P:?251335->bool) (a:?251335))
      ==> (if (P:?251335->bool) (h:?251335) /\
              (P:?251335->bool) (h':?251335) /\
              (R:?251335->?251335->bool) (h:?251335) (h':?251335)
           then (LENGTH:(?251335)list->num) (t:(?251335)list) =
                (LENGTH:(?251335)list->num) (t':(?251335)list)
           else (h:?251335) = (h':?251335) /\
                (LEX:(?251335->?251335->bool)->(?251335)list->(?251335)list->bool)
                (\(x:?251335) (y:?251335).
                     (P:?251335->bool) (x:?251335) /\
                     (P:?251335->bool) (y:?251335) /\
                     (R:?251335->?251335->bool) (x:?251335) (y:?251335))
                (t:(?251335)list)
                (t':(?251335)list)) [20]
        by MIZ3_HOL_BRANCHES [""; ""] 3 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),10,9,11,14,18;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LEX; MEM]),10,9,20;
  qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT LIST_INDUCT_TAC),3,4,6,8;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Subterm relationship.                                                     *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("subterm",(12,"right"));;
parse_as_infix("psubterm",(12,"right"));;

let subterm_RULES,subterm_INDUCT,subterm_CASES = new_inductive_definition
  `(!t. t subterm t) /\
   (!s a f args. s subterm a /\ MEM a args ==> s subterm (Fn f args))`;;

let psubterm = new_definition
  `s psubterm t <=> s subterm t /\ ~(s = t)`;;

(* ------------------------------------------------------------------------- *)
(* A lemma we don't seem able to avoid.                                      *)
(* ------------------------------------------------------------------------- *)

let DESCENDANT_SMALLER = Miz3_inline.prove
 (`!f args s. MEM s args ==> termsize s < termsize (Fn f args)`,
  ("@binding:Logic/lpo.ml:312:4:DESCENDANT_SMALLER:0", {miz|!(f:num) (args:(term)list) (s:term).
    (MEM:term->(term)list->bool) (s:term) (args:(term)list)
    ==> (termsize:term->num) (s:term) <
        (termsize:term->num)
        ((Fn:num->(term)list->term) (f:num) (args:(term)list)) [1]
proof
  let f be num;
  !(s:term).
      (MEM:term->(term)list->bool) (s:term) []
      ==> (termsize:term->num) (s:term) <
          (ITLIST:(num->num->num)->(num)list->num->num)
          ((+):num->num->num)
          ((MAP:(term->num)->(term)list->(num)list)
           (termsize:term->num)
          [])
          1 [2] by REWRITE_TAC [MEM; MAP; ITLIST];
  !(h:term) (t:(term)list).
      (!(s:term).
           (MEM:term->(term)list->bool) (s:term) (t:(term)list)
           ==> (termsize:term->num) (s:term) <
               (ITLIST:(num->num->num)->(num)list->num->num)
               ((+):num->num->num)
               ((MAP:(term->num)->(term)list->(num)list)
                (termsize:term->num)
               (t:(term)list))
               1)
      ==> (!(s:term).
               (MEM:term->(term)list->bool) (s:term)
               ((CONS:term->(term)list->(term)list) (h:term)
               (t:(term)list))
               ==> (termsize:term->num) (s:term) <
                   (ITLIST:(num->num->num)->(num)list->num->num)
                   ((+):num->num->num)
                   ((MAP:(term->num)->(term)list->(num)list)
                    (termsize:term->num)
                   ((CONS:term->(term)list->(term)list) (h:term)
                   (t:(term)list)))
                   1) [3]
  proof
    let h be term;
    let t be (term)list;
    assume !(s:term).
               (MEM:term->(term)list->bool) (s:term) (t:(term)list)
               ==> (termsize:term->num) (s:term) <
                   (ITLIST:(num->num->num)->(num)list->num->num)
                   ((+):num->num->num)
                   ((MAP:(term->num)->(term)list->(num)list)
                    (termsize:term->num)
                   (t:(term)list))
                   1 [4];
    !(s:term).
        (s:term) = (h:term) \/
        (MEM:term->(term)list->bool) (s:term) (t:(term)list)
        ==> (termsize:term->num) (s:term) <
            (termsize:term->num) (h:term) +
            (ITLIST:(num->num->num)->(num)list->num->num)
            ((+):num->num->num)
            ((MAP:(term->num)->(term)list->(num)list)
             (termsize:term->num)
            (t:(term)list))
            1 [5] by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC
  [ARITH_RULE (parse_term "0 < b ==> a < a + b");
  ARITH_RULE (parse_term "a < c ==> a < b + c");
  ITLIST_ADD_1_POS]),4;
  qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [MEM; MAP; ITLIST]),4,5;
  !(args:(term)list) (s:term).
      (MEM:term->(term)list->bool) (s:term) (args:(term)list)
      ==> (termsize:term->num) (s:term) <
          (ITLIST:(num->num->num)->(num)list->num->num)
          ((+):num->num->num)
          ((MAP:(term->num)->(term)list->(num)list)
           (termsize:term->num)
          (args:(term)list))
          1 [6] by MIZ3_HOL_BRANCHES [] 2 (LIST_INDUCT_TAC),2,3;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [termsize]),6;
|miz}));;

let DESCENDANT_DISTINCT = Miz3_inline.prove
 (`!f args. ~(MEM (Fn f args) args)`,
  ("@binding:Logic/lpo.ml:319:4:DESCENDANT_DISTINCT:0", {miz|!(f:num) (args:(term)list).
    ~(MEM:term->(term)list->bool)
     ((Fn:num->(term)list->term) (f:num) (args:(term)list))
     (args:(term)list) [1] by MESON_TAC [DESCENDANT_SMALLER; LT_REFL];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Trivial properties of subterm and psubterm relations.                     *)
(* ------------------------------------------------------------------------- *)

let SUBTERM_REFL = Miz3_inline.prove
 (`!t. t subterm t`,
  ("@binding:Logic/lpo.ml:327:4:SUBTERM_REFL:0", {miz|!(t:term). (t:term) subterm (t:term) [1] by REWRITE_TAC [subterm_RULES];
|miz}));;

let SUBTERM_TRANS = Miz3_inline.prove
 (`!s t u. s subterm t /\ t subterm u ==> s subterm u`,
  ("@binding:Logic/lpo.ml:331:4:SUBTERM_TRANS:0", {miz|!(s:term) (t:term) (u:term).
    (s:term) subterm (t:term) /\ (t:term) subterm (u:term)
    ==> (s:term) subterm (u:term) [1]
proof
  !(s:term) (a:term) (f:num) (args:(term)list).
      (!(s':term).
           (s':term) subterm (s:term) ==> (s':term) subterm (a:term)) /\
      (MEM:term->(term)list->bool) (a:term) (args:(term)list)
      ==> (!(s':term).
               (s':term) subterm (s:term)
               ==> (s':term) subterm
                   (Fn:num->(term)list->term) (f:num) (args:(term)list)) [2]
    by MESON_TAC [subterm_RULES];
  (!(t:term) (s:term).
       (s:term) subterm (t:term) ==> (s:term) subterm (t:term)) /\
  (!(s:term) (a:term) (f:num) (args:(term)list).
       (!(s':term).
            (s':term) subterm (s:term) ==> (s':term) subterm (a:term)) /\
       (MEM:term->(term)list->bool) (a:term) (args:(term)list)
       ==> (!(s':term).
                (s':term) subterm (s:term)
                ==> (s':term) subterm
                    (Fn:num->(term)list->term) (f:num)
                    (args:(term)list))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC []),2;
  !(t:term) (u:term).
      (t:term) subterm (u:term)
      ==> (!(s:term).
               (s:term) subterm (t:term) ==> (s:term) subterm (u:term)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC subterm_INDUCT),3;
qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term "!t u. t subterm u ==> !s. s subterm t ==> s subterm u")
  (fun th -> MESON_TAC [th])),4;
|miz}));;

let SUBTERM_ANTISYM = Miz3_inline.prove
 (`!s t. s subterm t /\ t subterm s ==> (s = t)`,
  ("@binding:Logic/lpo.ml:337:4:SUBTERM_ANTISYM:0", {miz|!(s:term) (t:term).
    (s:term) subterm (t:term) /\ (t:term) subterm (s:term)
    ==> (s:term) = (t:term) [1]
proof
  !(v:num) (t:term).
      (V:num->term) (v:num) subterm (t:term) /\
      (t:term) subterm (V:num->term) (v:num)
      ==> (V:num->term) (v:num) = (t:term) [2]
  proof
    let v be num;
    let t be term;
    ((t:term) = (V:num->term) (v:num) \/
     (?(a:term) (f:num) (args:(term)list).
          (t:term) =
          (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
          (V:num->term) (v:num) subterm (a:term) /\
          (MEM:term->(term)list->bool) (a:term) (args:(term)list))) /\
    ((V:num->term) (v:num) = (t:term) \/
     (?(a:term) (f:num) (args:(term)list).
          (V:num->term) (v:num) =
          (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
          (t:term) subterm (a:term) /\
          (MEM:term->(term)list->bool) (a:term) (args:(term)list)))
    ==> (V:num->term) (v:num) = (t:term) [3] by SIMP_TAC [term_DISTINCT];
  qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [subterm_CASES]),3;
  !(s:num) (l:(term)list).
      (ALL:(term->bool)->(term)list->bool)
      (\(s:term).
           !(t:term).
               (s:term) subterm (t:term) /\ (t:term) subterm (s:term)
               ==> (s:term) = (t:term))
      (l:(term)list)
      ==> (!(t:term).
               (Fn:num->(term)list->term) (s:num) (l:(term)list) subterm
               (t:term) /\
               (t:term) subterm
               (Fn:num->(term)list->term) (s:num) (l:(term)list)
               ==> (Fn:num->(term)list->term) (s:num) (l:(term)list) =
                   (t:term)) [4]
  proof
    let s be num;
    let l be (term)list;
    (!(x:term).
         (MEM:term->(term)list->bool) (x:term) (l:(term)list)
         ==> (!(t:term).
                  (x:term) subterm (t:term) /\
                  (t:term) subterm (x:term)
                  ==> (x:term) = (t:term)))
    ==> (!(t:term).
             (Fn:num->(term)list->term) (s:num) (l:(term)list) subterm
             (t:term) /\
             (t:term) subterm
             (Fn:num->(term)list->term) (s:num) (l:(term)list)
             ==> (Fn:num->(term)list->term) (s:num) (l:(term)list) =
                 (t:term)) [5]
    proof
      assume !(x:term).
                 (MEM:term->(term)list->bool) (x:term) (l:(term)list)
                 ==> (!(t:term).
                          (x:term) subterm (t:term) /\
                          (t:term) subterm (x:term)
                          ==> (x:term) = (t:term)) [6];
      !(t:term).
          (Fn:num->(term)list->term) (s:num) (l:(term)list) subterm
          (t:term) /\
          (t:term) subterm
          (Fn:num->(term)list->term) (s:num) (l:(term)list)
          ==> (Fn:num->(term)list->term) (s:num) (l:(term)list) =
              (t:term) [7]
      proof
        let t be term;
        (Fn:num->(term)list->term) (s:num) (l:(term)list) subterm
        (t:term)
        ==> (t:term) subterm
            (Fn:num->(term)list->term) (s:num) (l:(term)list)
        ==> (Fn:num->(term)list->term) (s:num) (l:(term)list) =
            (t:term) [8]
        proof
          assume (Fn:num->(term)list->term) (s:num) (l:(term)list) subterm
                 (t:term) [9];
          !(a:term) (args:(term)list) (f:num).
              (MEM:term->(term)list->bool) (a:term) (args:(term)list)
              ==> (t:term) subterm (a:term)
              ==> (args:(term)list) = (l:(term)list)
              ==> (f:num) = (s:num)
              ==> (t:term) =
                  (Fn:num->(term)list->term) (s:num) (l:(term)list) [10]
          proof
            let a be term;
            let args be (term)list;
            let f be num;
            assume (MEM:term->(term)list->bool) (a:term)
                   (args:(term)list) [11];
            assume (t:term) subterm (a:term) [12];
            assume (args:(term)list) = (l:(term)list) [13];
            assume (f:num) = (s:num) [14];
            (MEM:term->(term)list->bool) (a:term) (l:(term)list)
            ==> (t:term) =
                (Fn:num->(term)list->term) (s:num) (l:(term)list) [15]
            proof
              assume (MEM:term->(term)list->bool) (a:term) (l:(term)list) [16];
            qed
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [subterm_RULES; SUBTERM_TRANS]),6,9,12,16;
            (t:term) =
            (Fn:num->(term)list->term) (s:num) (l:(term)list) [17]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REPEAT (FIRST_X_ASSUM SUBST_ALL_TAC)),6,9,14,13,12,11,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),6,9,14,13,12,11,17;
          (t:term) = (Fn:num->(term)list->term) (s:num) (l:(term)list) \/
          (?(a:term) (f:num) (args:(term)list).
               ((f:num) = (s:num) /\
                (args:(term)list) = (l:(term)list)) /\
               (t:term) subterm (a:term) /\
               (MEM:term->(term)list->bool) (a:term) (args:(term)list))
          ==> (t:term) =
              (Fn:num->(term)list->term) (s:num) (l:(term)list) [18]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (STRIP_TAC),6,9,10;
          (Fn:num->(term)list->term) (s:num) (l:(term)list) = (t:term) \/
          (?(a:term) (f:num) (args:(term)list).
               ((s:num) = (f:num) /\
                (l:(term)list) = (args:(term)list)) /\
               (t:term) subterm (a:term) /\
               (MEM:term->(term)list->bool) (a:term) (args:(term)list))
          ==> (Fn:num->(term)list->term) (s:num) (l:(term)list) =
              (t:term) [19]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV SYM_CONV)),6,9,18;
          (Fn:num->(term)list->term) (s:num) (l:(term)list) = (t:term) \/
          (?(a:term) (f:num) (args:(term)list).
               (Fn:num->(term)list->term) (s:num) (l:(term)list) =
               (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
               (t:term) subterm (a:term) /\
               (MEM:term->(term)list->bool) (a:term) (args:(term)list))
          ==> (Fn:num->(term)list->term) (s:num) (l:(term)list) =
              (t:term) [20]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [term_INJ]),6,9,19;
        qed
          by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [subterm_CASES]),6,9,20;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),6,8;
    qed by MIZ3_HOL_BRANCHES [""] 1 (GEN_TAC),6,7;
    (ALL:(term->bool)->(term)list->bool)
    (\(s:term).
         !(t:term).
             (s:term) subterm (t:term) /\ (t:term) subterm (s:term)
             ==> (s:term) = (t:term))
    (l:(term)list)
    ==> (!(t:term).
             (Fn:num->(term)list->term) (s:num) (l:(term)list) subterm
             (t:term) /\
             (t:term) subterm
             (Fn:num->(term)list->term) (s:num) (l:(term)list)
             ==> (Fn:num->(term)list->term) (s:num) (l:(term)list) =
                 (t:term)) [21]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM ALL_MEM]),5;
  qed by MIZ3_HOL_BRANCHES [] 1 (ALL_TAC),21;
  (!(v:num) (t:term).
       (V:num->term) (v:num) subterm (t:term) /\
       (t:term) subterm (V:num->term) (v:num)
       ==> (V:num->term) (v:num) = (t:term)) /\
  (!(s:num) (l:(term)list).
       (ALL:(term->bool)->(term)list->bool)
       (\(s:term).
            !(t:term).
                (s:term) subterm (t:term) /\ (t:term) subterm (s:term)
                ==> (s:term) = (t:term))
       (l:(term)list)
       ==> (!(t:term).
                (Fn:num->(term)list->term) (s:num) (l:(term)list) subterm
                (t:term) /\
                (t:term) subterm
                (Fn:num->(term)list->term) (s:num) (l:(term)list)
                ==> (Fn:num->(term)list->term) (s:num) (l:(term)list) =
                    (t:term))) [22]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT CONJ_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),22;
|miz}));;

let SUBTERM_FVT = Miz3_inline.prove
 (`!x t. x IN FVT(t) ==> V(x) subterm t`,
  ("@binding:Logic/lpo.ml:348:4:SUBTERM_FVT:0", {miz|!(x:num) (t:term).
    (x:num) IN (FVT:term->num->bool) (t:term)
    ==> (V:num->term) (x:num) subterm (t:term) [1]
proof
  let x be num;
  !(s:num) (l:(term)list).
      (!(x':term).
           (MEM:term->(term)list->bool) (x':term) (l:(term)list)
           ==> (x:num) IN (FVT:term->num->bool) (x':term)
           ==> (V:num->term) (x:num) subterm (x':term))
      ==> (?(x':num->bool).
               (x:num) IN (x':num->bool) /\
               (?(x:term).
                    (MEM:term->(term)list->bool) (x:term)
                    (l:(term)list) /\
                    (x':num->bool) = (FVT:term->num->bool) (x:term)))
      ==> (V:num->term) (x:num) subterm
          (Fn:num->(term)list->term) (s:num) (l:(term)list) [2]
    by MESON_TAC [subterm_RULES];
  !(s:num) (l:(term)list).
      (ALL:(term->bool)->(term)list->bool)
      (\(t:term).
           (x:num) IN (FVT:term->num->bool) (t:term)
           ==> (V:num->term) (x:num) subterm (t:term))
      (l:(term)list)
      ==> (EX:((num->bool)->bool)->(num->bool)list->bool)
          (\(s:num->bool). (x:num) IN (s:num->bool))
          ((MAP:(term->num->bool)->(term)list->(num->bool)list)
           (FVT:term->num->bool)
          (l:(term)list))
      ==> (V:num->term) (x:num) subterm
          (Fn:num->(term)list->term) (s:num) (l:(term)list) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MEM_MAP; GSYM EX_MEM; GSYM ALL_MEM]),2;
  (!(v:num).
       (x:num) IN (FVT:term->num->bool) ((V:num->term) (v:num))
       ==> (V:num->term) (x:num) subterm (V:num->term) (v:num)) /\
  (!(s:num) (l:(term)list).
       (ALL:(term->bool)->(term)list->bool)
       (\(t:term).
            (x:num) IN (FVT:term->num->bool) (t:term)
            ==> (V:num->term) (x:num) subterm (t:term))
       (l:(term)list)
       ==> (x:num) IN
           (FVT:term->num->bool)
           ((Fn:num->(term)list->term) (s:num) (l:(term)list))
       ==> (V:num->term) (x:num) subterm
           (Fn:num->(term)list->term) (s:num) (l:(term)list)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [FVT; IN_SING; IN_LIST_UNION; SUBTERM_REFL]),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),4;
|miz}));;

let PSUBTERM_ANTISYM = Miz3_inline.prove
 (`!s t. ~(s psubterm t /\ t psubterm s)`,
  ("@binding:Logic/lpo.ml:355:4:PSUBTERM_ANTISYM:0", {miz|!(s:term) (t:term).
    ~((s:term) psubterm (t:term) /\ (t:term) psubterm (s:term)) [1]
proof
  !(s:term) (t:term).
      ~(((s:term) subterm (t:term) /\ ~((s:term) = (t:term))) /\
        (t:term) subterm (s:term) /\
        ~((t:term) = (s:term))) [2] by MESON_TAC [SUBTERM_ANTISYM];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [psubterm]),2;
|miz}));;

let SUBTERM_PSUBTERM_TRANS = Miz3_inline.prove
 (`!s t u. s subterm t /\ t psubterm u ==> s psubterm u`,
  ("@binding:Logic/lpo.ml:359:4:SUBTERM_PSUBTERM_TRANS:0", {miz|!(s:term) (t:term) (u:term).
    (s:term) subterm (t:term) /\ (t:term) psubterm (u:term)
    ==> (s:term) psubterm (u:term) [1]
proof
  !(s:term) (t:term) (u:term).
      (s:term) subterm (t:term) /\
      (t:term) subterm (u:term) /\
      ~((t:term) = (u:term))
      ==> (s:term) subterm (u:term) /\ ~((s:term) = (u:term)) [2]
    by MESON_TAC [SUBTERM_TRANS; SUBTERM_ANTISYM];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [psubterm]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Useful alternative characterization of psubterm.                          *)
(* ------------------------------------------------------------------------- *)

let PSUBTERM_CASES = Miz3_inline.prove
 (`!s t. s psubterm t <=>
         ?f args u. (t = Fn f args) /\ MEM u args /\ s subterm u`,
  ("@binding:Logic/lpo.ml:367:4:PSUBTERM_CASES:0", {miz|!(s:term) (t:term).
    ((s:term) psubterm (t:term)) =
    (?(f:num) (args:(term)list) (u:term).
         (t:term) =
         (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
         (MEM:term->(term)list->bool) (u:term) (args:(term)list) /\
         (s:term) subterm (u:term)) [1]
proof
  !(t:term) (s:term).
      ((s:term) psubterm (t:term)) =
      (?(f:num) (args:(term)list) (u:term).
           (t:term) =
           (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
           (MEM:term->(term)list->bool) (u:term) (args:(term)list) /\
           (s:term) subterm (u:term)) [2]
  proof
    let t s be term;
    ~((s:term) = (t:term))
    ==> (s:term) subterm (t:term)
    ==> (?(f:num) (args:(term)list) (u:term).
             (t:term) =
             (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
             (MEM:term->(term)list->bool) (u:term) (args:(term)list) /\
             (s:term) subterm (u:term)) [3]
    proof
      assume ~((s:term) = (t:term)) [4];
      (t:term) = (s:term) \/
      (?(a:term) (f:num) (args:(term)list).
           (t:term) =
           (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
           (s:term) subterm (a:term) /\
           (MEM:term->(term)list->bool) (a:term) (args:(term)list))
      ==> (?(f:num) (args:(term)list) (u:term).
               (t:term) =
               (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
               (MEM:term->(term)list->bool) (u:term) (args:(term)list) /\
               (s:term) subterm (u:term)) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),4;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [subterm_CASES]),4,5;
    (s:term) subterm (t:term) /\ ~((s:term) = (t:term))
    ==> (?(f:num) (args:(term)list) (u:term).
             (t:term) =
             (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
             (MEM:term->(term)list->bool) (u:term) (args:(term)list) /\
             (s:term) subterm (u:term)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)),3;
    (s:term) psubterm (t:term)
    ==> (?(f:num) (args:(term)list) (u:term).
             (t:term) =
             (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
             (MEM:term->(term)list->bool) (u:term) (args:(term)list) /\
             (s:term) subterm (u:term)) [7]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [psubterm]),6;
    !(f:num) (args:(term)list) (a:term).
        (t:term) = (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
        (MEM:term->(term)list->bool) (a:term) (args:(term)list) /\
        (s:term) subterm (a:term)
        ==> (s:term) psubterm (t:term) [8]
    proof
      let f be num;
      let args be (term)list;
      let a be term;
      (s:term) subterm (a:term)
      ==> (MEM:term->(term)list->bool) (a:term) (args:(term)list)
      ==> (t:term) =
          (Fn:num->(term)list->term) (f:num) (args:(term)list)
      ==> (s:term) psubterm (t:term) [9]
      proof
        assume (s:term) subterm (a:term) [10];
        assume (MEM:term->(term)list->bool) (a:term) (args:(term)list) [11];
        assume (t:term) =
               (Fn:num->(term)list->term) (f:num) (args:(term)list) [12];
        (a:term) subterm
        (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
        ~((a:term) =
          (Fn:num->(term)list->term) (f:num) (args:(term)list)) [13]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [DESCENDANT_DISTINCT; subterm_RULES]),12,11,10;
        (s:term) subterm (a:term) /\
        (a:term) psubterm
        (Fn:num->(term)list->term) (f:num) (args:(term)list) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [psubterm]),12,11,10,13;
        ?(t:term).
            (s:term) subterm (t:term) /\
            (t:term) psubterm
            (Fn:num->(term)list->term) (f:num) (args:(term)list) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "a:term")),12,11,10,14;
        (s:term) psubterm
        (Fn:num->(term)list->term) (f:num) (args:(term)list) [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC SUBTERM_PSUBTERM_TRANS),12,11,10,15;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),12,11,10,16;
    qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),9;
    !(f:num) (args:(term)list) (u:term).
        (t:term) = (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
        (MEM:term->(term)list->bool) (u:term) (args:(term)list) /\
        (s:term) subterm (u:term)
        ==> (s:term) psubterm (t:term) [17]
      by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "f:num"; parse_term "args:term list"; parse_term "a:term"]),8;
    (?(f:num) (args:(term)list) (u:term).
         (t:term) =
         (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
         (MEM:term->(term)list->bool) (u:term) (args:(term)list) /\
         (s:term) subterm (u:term))
    ==> (s:term) psubterm (t:term) [18]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),17;
  qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),7,18;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Stability of subterm relationships under instantiation.                   *)
(* ------------------------------------------------------------------------- *)

let SUBTERM_INSTANTIATION = Miz3_inline.prove
 (`!i s t. s subterm t ==> (termsubst i s) subterm (termsubst i t)`,
  ("@binding:Logic/lpo.ml:385:4:SUBTERM_INSTANTIATION:0", {miz|!(i:num->term) (s:term) (t:term).
    (s:term) subterm (t:term)
    ==> (termsubst:(num->term)->term->term) (i:num->term) (s:term) subterm
        (termsubst:(num->term)->term->term) (i:num->term) (t:term) [1]
proof
  let i be num->term;
  !(s:term) (a:term) (f:num) (args:(term)list).
      (termsubst:(num->term)->term->term) (i:num->term) (s:term) subterm
      (termsubst:(num->term)->term->term) (i:num->term) (a:term) /\
      (MEM:term->(term)list->bool) (a:term) (args:(term)list)
      ==> (termsubst:(num->term)->term->term) (i:num->term) (s:term) subterm
          (Fn:num->(term)list->term) (f:num)
          ((MAP:(term->term)->(term)list->(term)list)
           ((termsubst:(num->term)->term->term) (i:num->term))
          (args:(term)list)) [2]
    by ASM_MESON_TAC [MEM_MAP; subterm_RULES];
  (!(t:term).
       (termsubst:(num->term)->term->term) (i:num->term) (t:term) subterm
       (termsubst:(num->term)->term->term) (i:num->term) (t:term)) /\
  (!(s:term) (a:term) (f:num) (args:(term)list).
       (termsubst:(num->term)->term->term) (i:num->term) (s:term) subterm
       (termsubst:(num->term)->term->term) (i:num->term) (a:term) /\
       (MEM:term->(term)list->bool) (a:term) (args:(term)list)
       ==> (termsubst:(num->term)->term->term) (i:num->term) (s:term) subterm
           (termsubst:(num->term)->term->term) (i:num->term)
           ((Fn:num->(term)list->term) (f:num) (args:(term)list))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [termsubst; subterm_RULES]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC subterm_INDUCT),3;
|miz}));;

let PSUBTERM_INSTANTIATION = Miz3_inline.prove
 (`!i s t. s psubterm t ==> (termsubst i s) psubterm (termsubst i t)`,
  ("@binding:Logic/lpo.ml:391:4:PSUBTERM_INSTANTIATION:0", {miz|!(i:num->term) (s:term) (t:term).
    (s:term) psubterm (t:term)
    ==> (termsubst:(num->term)->term->term) (i:num->term) (s:term) psubterm
        (termsubst:(num->term)->term->term) (i:num->term) (t:term) [1]
proof
  !(s:term) (t:term) (i:num->term).
      (s:term) psubterm (t:term)
      ==> (termsubst:(num->term)->term->term) (i:num->term) (s:term) psubterm
          (termsubst:(num->term)->term->term) (i:num->term) (t:term) [2]
  proof
    let s t be term;
    let i be num->term;
    !(f:num).
        (?(args:(term)list) (u:term).
             (t:term) =
             (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
             (MEM:term->(term)list->bool) (u:term) (args:(term)list) /\
             (s:term) subterm (u:term))
        ==> (?(args:(term)list) (u:term).
                 (termsubst:(num->term)->term->term) (i:num->term)
                 (t:term) =
                 (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
                 (MEM:term->(term)list->bool) (u:term)
                 (args:(term)list) /\
                 (termsubst:(num->term)->term->term) (i:num->term)
                 (s:term) subterm
                 (u:term)) [3]
    proof
      let f be num;
      !(args:(term)list) (u:term).
          (t:term) =
          (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
          (MEM:term->(term)list->bool) (u:term) (args:(term)list) /\
          (s:term) subterm (u:term)
          ==> (?(args:(term)list) (u:term).
                   (termsubst:(num->term)->term->term) (i:num->term)
                   (t:term) =
                   (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
                   (MEM:term->(term)list->bool) (u:term)
                   (args:(term)list) /\
                   (termsubst:(num->term)->term->term) (i:num->term)
                   (s:term) subterm
                   (u:term)) [4]
      proof
        let args be (term)list;
        let u be term;
        (s:term) subterm (u:term)
        ==> (MEM:term->(term)list->bool) (u:term) (args:(term)list)
        ==> (t:term) =
            (Fn:num->(term)list->term) (f:num) (args:(term)list)
        ==> (?(args:(term)list) (u:term).
                 (termsubst:(num->term)->term->term) (i:num->term)
                 (t:term) =
                 (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
                 (MEM:term->(term)list->bool) (u:term)
                 (args:(term)list) /\
                 (termsubst:(num->term)->term->term) (i:num->term)
                 (s:term) subterm
                 (u:term)) [5]
        proof
          assume (s:term) subterm (u:term) [6];
          assume (MEM:term->(term)list->bool) (u:term)
                 (args:(term)list) [7];
          assume (t:term) =
                 (Fn:num->(term)list->term) (f:num) (args:(term)list) [8];
          (?(x:term).
               (MEM:term->(term)list->bool) (x:term) (args:(term)list) /\
               (termsubst:(num->term)->term->term) (i:num->term)
               (u:term) =
               (termsubst:(num->term)->term->term) (i:num->term)
               (x:term)) /\
          (termsubst:(num->term)->term->term) (i:num->term) (s:term) subterm
          (termsubst:(num->term)->term->term) (i:num->term) (u:term) [9]
            by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [SUBTERM_INSTANTIATION]),8,7,6;
          (termsubst:(num->term)->term->term) (i:num->term) (t:term) =
          (Fn:num->(term)list->term) (f:num)
          ((MAP:(term->term)->(term)list->(term)list)
           ((termsubst:(num->term)->term->term) (i:num->term))
          (args:(term)list)) /\
          (MEM:term->(term)list->bool)
          ((termsubst:(num->term)->term->term) (i:num->term) (u:term))
          ((MAP:(term->term)->(term)list->(term)list)
           ((termsubst:(num->term)->term->term) (i:num->term))
          (args:(term)list)) /\
          (termsubst:(num->term)->term->term) (i:num->term) (s:term) subterm
          (termsubst:(num->term)->term->term) (i:num->term) (u:term) [10]
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [MEM_MAP; termsubst]),8,7,6,9;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "MAP (termsubst i) args"; parse_term "termsubst i u"]),8,7,6,10;
      qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),5;
    qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),4;
    (?(f:num) (args:(term)list) (u:term).
         (t:term) =
         (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
         (MEM:term->(term)list->bool) (u:term) (args:(term)list) /\
         (s:term) subterm (u:term))
    ==> (?(f:num) (args:(term)list) (u:term).
             (termsubst:(num->term)->term->term) (i:num->term) (t:term) =
             (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
             (MEM:term->(term)list->bool) (u:term) (args:(term)list) /\
             (termsubst:(num->term)->term->term) (i:num->term) (s:term) subterm
             (u:term)) [11]
      by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MONO_EXISTS),3;
  qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [PSUBTERM_CASES]),11;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Inductive definition of the LPO.                                          *)
(* ------------------------------------------------------------------------- *)

let lpo_RULES,lpo_INDUCT,lpo_CASES = new_inductive_definition
  `(!x s. x IN FVT(s) /\ ~(s = V x) ==> V x << s) /\
   (!fs sargs ft targs si.
          MEM si sargs /\ (Fn ft targs << si \/ (si = Fn ft targs))
          ==> Fn ft targs << Fn fs sargs) /\
   (!fs ft sargs targs.
          (fs > ft \/ (fs = ft) /\ LENGTH sargs > LENGTH targs) /\
          ALL (\ti. ti << Fn fs sargs) targs
          ==> Fn ft targs << Fn fs sargs) /\
   (!f sargs targs.
          ALL (\ti. ti << Fn f sargs) targs /\ LEX(<<) targs sargs
          ==> Fn f targs << Fn f sargs)`;;

(* ------------------------------------------------------------------------- *)
(* Nicer cases theorem; essentially a recursive version of the definition.   *)
(* ------------------------------------------------------------------------- *)

let LPO_CASES = Miz3_inline.prove
 (`(!s x. (s << V x) <=> F) /\
   (!x t. V x << t <=> x IN FVT(t) /\ ~(t = V x)) /\
   (!f fargs g gargs.
          Fn f fargs << Fn g gargs <=>
                (?gi. MEM gi gargs /\
                      (Fn f fargs << gi \/ (Fn f fargs = gi))) \/
                (!fi. MEM fi fargs ==> fi << Fn g gargs) /\
                ((f < g \/ (f = g) /\ (LENGTH fargs < LENGTH gargs)) \/
                 (f = g) /\ LEX(<<) fargs gargs))`,
  ("@binding:Logic/lpo.ml:422:4:LPO_CASES:0", {miz|(!(s:term) (x:num). ((s:term) << (V:num->term) (x:num)) = (F:bool)) /\
(!(x:num) (t:term).
     ((V:num->term) (x:num) << (t:term)) =
     ((x:num) IN (FVT:term->num->bool) (t:term) /\
      ~((t:term) = (V:num->term) (x:num)))) /\
(!(f:num) (fargs:(term)list) (g:num) (gargs:(term)list).
     ((Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
      (Fn:num->(term)list->term) (g:num) (gargs:(term)list)) =
     ((?(gi:term).
           (MEM:term->(term)list->bool) (gi:term) (gargs:(term)list) /\
           ((Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
            (gi:term) \/
            (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
            (gi:term))) \/
      (!(fi:term).
           (MEM:term->(term)list->bool) (fi:term) (fargs:(term)list)
           ==> (fi:term) <<
               (Fn:num->(term)list->term) (g:num) (gargs:(term)list)) /\
      (((f:num) < (g:num) \/
        (f:num) = (g:num) /\
        (LENGTH:(term)list->num) (fargs:(term)list) <
        (LENGTH:(term)list->num) (gargs:(term)list)) \/
       (f:num) = (g:num) /\
       (LEX:(term->term->bool)->(term)list->(term)list->bool)
       ((<<):term->term->bool)
       (fargs:(term)list)
       (gargs:(term)list)))) [1]
proof
  !(s:term) (x:num). ((s:term) << (V:num->term) (x:num)) = (F:bool) [2]
  proof
    let s be term;
    let x be num;
    ~(?(x':num).
      (s:term) = (V:num->term) (x':num) /\
      (x':num) = (x:num) /\
      ~((x:num) = (x':num))) [3] by MESON_TAC [];
    ((?(x':num).
          (s:term) = (V:num->term) (x':num) /\
          (x':num) IN (FVT:term->num->bool) ((V:num->term) (x:num)) /\
          ~((V:num->term) (x:num) = (V:num->term) (x':num))) \/
     (?(fs:num) (sargs:(term)list) (ft:num) (targs:(term)list) (si:term).
          (s:term) =
          (Fn:num->(term)list->term) (ft:num) (targs:(term)list) /\
          (V:num->term) (x:num) =
          (Fn:num->(term)list->term) (fs:num) (sargs:(term)list) /\
          (MEM:term->(term)list->bool) (si:term) (sargs:(term)list) /\
          ((Fn:num->(term)list->term) (ft:num) (targs:(term)list) <<
           (si:term) \/
           (si:term) =
           (Fn:num->(term)list->term) (ft:num) (targs:(term)list))) \/
     (?(fs:num) (ft:num) (sargs:(term)list) (targs:(term)list).
          (s:term) =
          (Fn:num->(term)list->term) (ft:num) (targs:(term)list) /\
          (V:num->term) (x:num) =
          (Fn:num->(term)list->term) (fs:num) (sargs:(term)list) /\
          ((fs:num) > (ft:num) \/
           (fs:num) = (ft:num) /\
           (LENGTH:(term)list->num) (sargs:(term)list) >
           (LENGTH:(term)list->num) (targs:(term)list)) /\
          (ALL:(term->bool)->(term)list->bool)
          (\(ti:term).
               (ti:term) <<
               (Fn:num->(term)list->term) (fs:num) (sargs:(term)list))
          (targs:(term)list)) \/
     (?(f:num) (sargs:(term)list) (targs:(term)list).
          (s:term) =
          (Fn:num->(term)list->term) (f:num) (targs:(term)list) /\
          (V:num->term) (x:num) =
          (Fn:num->(term)list->term) (f:num) (sargs:(term)list) /\
          (ALL:(term->bool)->(term)list->bool)
          (\(ti:term).
               (ti:term) <<
               (Fn:num->(term)list->term) (f:num) (sargs:(term)list))
          (targs:(term)list) /\
          (LEX:(term->term->bool)->(term)list->(term)list->bool)
          ((<<):term->term->bool)
          (targs:(term)list)
          (sargs:(term)list))) =
    (F:bool) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [term_DISTINCT; term_INJ; FVT; IN_SING; GSYM ALL_MEM; GT]),3;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [lpo_CASES]),4;
  !(t:term) (x:num).
      ((V:num->term) (x:num) << (t:term)) =
      ((x:num) IN (FVT:term->num->bool) (t:term) /\
       ~((t:term) = (V:num->term) (x:num))) [5]
  proof
    let t be term;
    let x be num;
    (?(x':num).
       (x':num) = (x:num) /\
       (x':num) IN (FVT:term->num->bool) (t:term) /\
       ~((V:num->term) (x':num) = (t:term))) =
    ((x:num) IN (FVT:term->num->bool) (t:term) /\
    ~((t:term) = (V:num->term) (x:num))) [6] from MESON_TAC [];
    (?(x':num).
         (x:num) = (x':num) /\
         (x':num) IN (FVT:term->num->bool) (t:term) /\
         ~((t:term) = (V:num->term) (x':num))) =
    ((x:num) IN (FVT:term->num->bool) (t:term) /\
     ~((t:term) = (V:num->term) (x:num))) [7]
      by MIZ3_HOL_BRANCHES [] 1 (TRY (CONV_TAC (LAND_CONV (ONCE_DEPTH_CONV SYM_CONV)))),6;
    ((?(x':num).
          (V:num->term) (x:num) = (V:num->term) (x':num) /\
          (x':num) IN (FVT:term->num->bool) (t:term) /\
          ~((t:term) = (V:num->term) (x':num))) \/
     (?(fs:num) (sargs:(term)list) (ft:num) (targs:(term)list) (si:term).
          (V:num->term) (x:num) =
          (Fn:num->(term)list->term) (ft:num) (targs:(term)list) /\
          (t:term) =
          (Fn:num->(term)list->term) (fs:num) (sargs:(term)list) /\
          (MEM:term->(term)list->bool) (si:term) (sargs:(term)list) /\
          ((Fn:num->(term)list->term) (ft:num) (targs:(term)list) <<
           (si:term) \/
           (si:term) =
           (Fn:num->(term)list->term) (ft:num) (targs:(term)list))) \/
     (?(fs:num) (ft:num) (sargs:(term)list) (targs:(term)list).
          (V:num->term) (x:num) =
          (Fn:num->(term)list->term) (ft:num) (targs:(term)list) /\
          (t:term) =
          (Fn:num->(term)list->term) (fs:num) (sargs:(term)list) /\
          ((fs:num) > (ft:num) \/
           (fs:num) = (ft:num) /\
           (LENGTH:(term)list->num) (sargs:(term)list) >
           (LENGTH:(term)list->num) (targs:(term)list)) /\
          (ALL:(term->bool)->(term)list->bool)
          (\(ti:term).
               (ti:term) <<
               (Fn:num->(term)list->term) (fs:num) (sargs:(term)list))
          (targs:(term)list)) \/
     (?(f:num) (sargs:(term)list) (targs:(term)list).
          (V:num->term) (x:num) =
          (Fn:num->(term)list->term) (f:num) (targs:(term)list) /\
          (t:term) =
          (Fn:num->(term)list->term) (f:num) (sargs:(term)list) /\
          (ALL:(term->bool)->(term)list->bool)
          (\(ti:term).
               (ti:term) <<
               (Fn:num->(term)list->term) (f:num) (sargs:(term)list))
          (targs:(term)list) /\
          (LEX:(term->term->bool)->(term)list->(term)list->bool)
          ((<<):term->term->bool)
          (targs:(term)list)
          (sargs:(term)list))) =
    ((x:num) IN (FVT:term->num->bool) (t:term) /\
     ~((t:term) = (V:num->term) (x:num))) [8]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [term_DISTINCT; term_INJ; FVT; IN_SING; GSYM ALL_MEM; GT]),7;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [lpo_CASES]),8;
  !(x:num) (t:term).
      ((V:num->term) (x:num) << (t:term)) =
      ((x:num) IN (FVT:term->num->bool) (t:term) /\
       ~((t:term) = (V:num->term) (x:num))) [9]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),5;
  !(f:num) (g:num) (fargs:(term)list) (gargs:(term)list).
      ((Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
       (Fn:num->(term)list->term) (g:num) (gargs:(term)list)) =
      ((?(gi:term).
            (MEM:term->(term)list->bool) (gi:term) (gargs:(term)list) /\
            ((Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
             (gi:term) \/
             (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
             (gi:term))) \/
       (!(fi:term).
            (MEM:term->(term)list->bool) (fi:term) (fargs:(term)list)
            ==> (fi:term) <<
                (Fn:num->(term)list->term) (g:num) (gargs:(term)list)) /\
       (((f:num) < (g:num) \/
         (f:num) = (g:num) /\
         (LENGTH:(term)list->num) (fargs:(term)list) <
         (LENGTH:(term)list->num) (gargs:(term)list)) \/
        (f:num) = (g:num) /\
        (LEX:(term->term->bool)->(term)list->(term)list->bool)
        ((<<):term->term->bool)
        (fargs:(term)list)
        (gargs:(term)list))) [10]
  proof
    let f g be num;
    let fargs gargs be (term)list;
    ((?(si:term).
        (MEM:term->(term)list->bool) (si:term) (gargs:(term)list) /\
        ((Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
         (si:term) \/
         (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
         (si:term))) \/
    ((f:num) < (g:num) \/
    (f:num) = (g:num) /\
    (LENGTH:(term)list->num) (fargs:(term)list) <
    (LENGTH:(term)list->num) (gargs:(term)list)) /\
    (!(x:term).
        (MEM:term->(term)list->bool) (x:term) (fargs:(term)list)
        ==> (x:term) <<
            (Fn:num->(term)list->term) (g:num) (gargs:(term)list)) \/
    (f:num) = (g:num) /\
    (!(x:term).
        (MEM:term->(term)list->bool) (x:term) (fargs:(term)list)
        ==> (x:term) <<
            (Fn:num->(term)list->term) (g:num) (gargs:(term)list)) /\
    (LEX:(term->term->bool)->(term)list->(term)list->bool)
    ((<<):term->term->bool)
    (fargs:(term)list)
    (gargs:(term)list)) =
    ((?(gi:term).
        (MEM:term->(term)list->bool) (gi:term) (gargs:(term)list) /\
        ((Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
         (gi:term) \/
         (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
         (gi:term))) \/
    (!(fi:term).
        (MEM:term->(term)list->bool) (fi:term) (fargs:(term)list)
        ==> (fi:term) <<
            (Fn:num->(term)list->term) (g:num) (gargs:(term)list)) /\
    (((f:num) < (g:num) \/
     (f:num) = (g:num) /\
     (LENGTH:(term)list->num) (fargs:(term)list) <
     (LENGTH:(term)list->num) (gargs:(term)list)) \/
    (f:num) = (g:num) /\
    (LEX:(term->term->bool)->(term)list->(term)list->bool)
    ((<<):term->term->bool)
    (fargs:(term)list)
    (gargs:(term)list))) [11] from MESON_TAC [];
    ((?(fs:num) (sargs:(term)list) (ft:num) (targs:(term)list) (si:term).
          ((ft:num) = (f:num) /\
           (targs:(term)list) = (fargs:(term)list)) /\
          ((fs:num) = (g:num) /\
           (sargs:(term)list) = (gargs:(term)list)) /\
          (MEM:term->(term)list->bool) (si:term) (gargs:(term)list) /\
          ((Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
           (si:term) \/
           (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
           (si:term))) \/
     (?(fs:num) (ft:num) (sargs:(term)list) (targs:(term)list).
          ((ft:num) = (f:num) /\
           (targs:(term)list) = (fargs:(term)list)) /\
          ((fs:num) = (g:num) /\
           (sargs:(term)list) = (gargs:(term)list)) /\
          ((f:num) < (g:num) \/
           (f:num) = (g:num) /\
           (LENGTH:(term)list->num) (fargs:(term)list) <
           (LENGTH:(term)list->num) (gargs:(term)list)) /\
          (!(x:term).
               (MEM:term->(term)list->bool) (x:term) (fargs:(term)list)
               ==> (x:term) <<
                   (Fn:num->(term)list->term) (g:num)
                   (gargs:(term)list))) \/
     (?(f':num) (sargs:(term)list) (targs:(term)list).
          ((f':num) = (f:num) /\
           (targs:(term)list) = (fargs:(term)list)) /\
          ((f:num) = (g:num) /\
           (sargs:(term)list) = (gargs:(term)list)) /\
          (!(x:term).
               (MEM:term->(term)list->bool) (x:term) (fargs:(term)list)
               ==> (x:term) <<
                   (Fn:num->(term)list->term) (g:num)
                   (gargs:(term)list)) /\
          (LEX:(term->term->bool)->(term)list->(term)list->bool)
          ((<<):term->term->bool)
          (fargs:(term)list)
          (gargs:(term)list))) =
    ((?(gi:term).
          (MEM:term->(term)list->bool) (gi:term) (gargs:(term)list) /\
          ((Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
           (gi:term) \/
           (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
           (gi:term))) \/
     (!(fi:term).
          (MEM:term->(term)list->bool) (fi:term) (fargs:(term)list)
          ==> (fi:term) <<
              (Fn:num->(term)list->term) (g:num) (gargs:(term)list)) /\
     (((f:num) < (g:num) \/
       (f:num) = (g:num) /\
       (LENGTH:(term)list->num) (fargs:(term)list) <
       (LENGTH:(term)list->num) (gargs:(term)list)) \/
      (f:num) = (g:num) /\
      (LEX:(term->term->bool)->(term)list->(term)list->bool)
      ((<<):term->term->bool)
      (fargs:(term)list)
      (gargs:(term)list))) [12]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM; EXISTS_REFL]),11;
    ((?(fs:num) (sargs:(term)list) (ft:num) (targs:(term)list) (si:term).
          ~((ft:num) = (f:num) /\
            (targs:(term)list) = (fargs:(term)list)
            ==> (fs:num) = (g:num) /\
                (sargs:(term)list) = (gargs:(term)list)
            ==> ~((MEM:term->(term)list->bool) (si:term)
                  (gargs:(term)list) /\
                  ((Fn:num->(term)list->term) (f:num)
                   (fargs:(term)list) <<
                   (si:term) \/
                   (Fn:num->(term)list->term) (f:num)
                   (fargs:(term)list) =
                   (si:term))))) \/
     (?(fs:num) (ft:num) (sargs:(term)list) (targs:(term)list).
          ~((ft:num) = (f:num) /\
            (targs:(term)list) = (fargs:(term)list)
            ==> (fs:num) = (g:num) /\
                (sargs:(term)list) = (gargs:(term)list)
            ==> ~(((f:num) < (g:num) \/
                   (f:num) = (g:num) /\
                   (LENGTH:(term)list->num) (fargs:(term)list) <
                   (LENGTH:(term)list->num) (gargs:(term)list)) /\
                  (!(x:term).
                       (MEM:term->(term)list->bool) (x:term)
                       (fargs:(term)list)
                       ==> (x:term) <<
                           (Fn:num->(term)list->term) (g:num)
                           (gargs:(term)list))))) \/
     (?(f':num) (sargs:(term)list) (targs:(term)list).
          ~((f':num) = (f:num) /\
            (targs:(term)list) = (fargs:(term)list)
            ==> (f:num) = (g:num) /\
                (sargs:(term)list) = (gargs:(term)list)
            ==> ~((!(x:term).
                       (MEM:term->(term)list->bool) (x:term)
                       (fargs:(term)list)
                       ==> (x:term) <<
                           (Fn:num->(term)list->term) (g:num)
                           (gargs:(term)list)) /\
                  (LEX:(term->term->bool)->(term)list->(term)list->bool)
                  ((<<):term->term->bool)
                  (fargs:(term)list)
                  (gargs:(term)list))))) =
    ((?(gi:term).
          (MEM:term->(term)list->bool) (gi:term) (gargs:(term)list) /\
          ((Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
           (gi:term) \/
           (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
           (gi:term))) \/
     (!(fi:term).
          (MEM:term->(term)list->bool) (fi:term) (fargs:(term)list)
          ==> (fi:term) <<
              (Fn:num->(term)list->term) (g:num) (gargs:(term)list)) /\
     (((f:num) < (g:num) \/
       (f:num) = (g:num) /\
       (LENGTH:(term)list->num) (fargs:(term)list) <
       (LENGTH:(term)list->num) (gargs:(term)list)) \/
      (f:num) = (g:num) /\
      (LEX:(term->term->bool)->(term)list->(term)list->bool)
      ((<<):term->term->bool)
      (fargs:(term)list)
      (gargs:(term)list))) [13]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_IMP; DE_MORGAN_THM]),12;
    ((?(fs:num) (sargs:(term)list) (ft:num) (targs:(term)list) (si:term).
          ~((ft:num) = (f:num) /\
            (targs:(term)list) = (fargs:(term)list)
            ==> (fs:num) = (g:num) /\
                (sargs:(term)list) = (gargs:(term)list)
            ==> ~((MEM:term->(term)list->bool) (si:term)
                  (sargs:(term)list) /\
                  ((Fn:num->(term)list->term) (ft:num)
                   (targs:(term)list) <<
                   (si:term) \/
                   (Fn:num->(term)list->term) (ft:num)
                   (targs:(term)list) =
                   (si:term))))) \/
     (?(fs:num) (ft:num) (sargs:(term)list) (targs:(term)list).
          ~((ft:num) = (f:num) /\
            (targs:(term)list) = (fargs:(term)list)
            ==> (fs:num) = (g:num) /\
                (sargs:(term)list) = (gargs:(term)list)
            ==> ~(((ft:num) < (fs:num) \/
                   (ft:num) = (fs:num) /\
                   (LENGTH:(term)list->num) (targs:(term)list) <
                   (LENGTH:(term)list->num) (sargs:(term)list)) /\
                  (!(x:term).
                       (MEM:term->(term)list->bool) (x:term)
                       (targs:(term)list)
                       ==> (x:term) <<
                           (Fn:num->(term)list->term) (fs:num)
                           (sargs:(term)list))))) \/
     (?(f':num) (sargs:(term)list) (targs:(term)list).
          ~((f':num) = (f:num) /\
            (targs:(term)list) = (fargs:(term)list)
            ==> (f':num) = (g:num) /\
                (sargs:(term)list) = (gargs:(term)list)
            ==> ~((!(x:term).
                       (MEM:term->(term)list->bool) (x:term)
                       (targs:(term)list)
                       ==> (x:term) <<
                           (Fn:num->(term)list->term) (f':num)
                           (sargs:(term)list)) /\
                  (LEX:(term->term->bool)->(term)list->(term)list->bool)
                  ((<<):term->term->bool)
                  (targs:(term)list)
                  (sargs:(term)list))))) =
    ((?(gi:term).
          (MEM:term->(term)list->bool) (gi:term) (gargs:(term)list) /\
          ((Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
           (gi:term) \/
           (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
           (gi:term))) \/
     (!(fi:term).
          (MEM:term->(term)list->bool) (fi:term) (fargs:(term)list)
          ==> (fi:term) <<
              (Fn:num->(term)list->term) (g:num) (gargs:(term)list)) /\
     (((f:num) < (g:num) \/
       (f:num) = (g:num) /\
       (LENGTH:(term)list->num) (fargs:(term)list) <
       (LENGTH:(term)list->num) (gargs:(term)list)) \/
      (f:num) = (g:num) /\
      (LEX:(term->term->bool)->(term)list->(term)list->bool)
      ((<<):term->term->bool)
      (fargs:(term)list)
      (gargs:(term)list))) [14]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC []),13;
    ((?(fs:num) (sargs:(term)list) (ft:num) (targs:(term)list) (si:term).
          ((ft:num) = (f:num) /\
           (targs:(term)list) = (fargs:(term)list)) /\
          ((fs:num) = (g:num) /\
           (sargs:(term)list) = (gargs:(term)list)) /\
          (MEM:term->(term)list->bool) (si:term) (sargs:(term)list) /\
          ((Fn:num->(term)list->term) (ft:num) (targs:(term)list) <<
           (si:term) \/
           (Fn:num->(term)list->term) (ft:num) (targs:(term)list) =
           (si:term))) \/
     (?(fs:num) (ft:num) (sargs:(term)list) (targs:(term)list).
          ((ft:num) = (f:num) /\
           (targs:(term)list) = (fargs:(term)list)) /\
          ((fs:num) = (g:num) /\
           (sargs:(term)list) = (gargs:(term)list)) /\
          ((ft:num) < (fs:num) \/
           (ft:num) = (fs:num) /\
           (LENGTH:(term)list->num) (targs:(term)list) <
           (LENGTH:(term)list->num) (sargs:(term)list)) /\
          (!(x:term).
               (MEM:term->(term)list->bool) (x:term) (targs:(term)list)
               ==> (x:term) <<
                   (Fn:num->(term)list->term) (fs:num)
                   (sargs:(term)list))) \/
     (?(f':num) (sargs:(term)list) (targs:(term)list).
          ((f':num) = (f:num) /\
           (targs:(term)list) = (fargs:(term)list)) /\
          ((f':num) = (g:num) /\
           (sargs:(term)list) = (gargs:(term)list)) /\
          (!(x:term).
               (MEM:term->(term)list->bool) (x:term) (targs:(term)list)
               ==> (x:term) <<
                   (Fn:num->(term)list->term) (f':num)
                   (sargs:(term)list)) /\
          (LEX:(term->term->bool)->(term)list->(term)list->bool)
          ((<<):term->term->bool)
          (targs:(term)list)
          (sargs:(term)list))) =
    ((?(gi:term).
          (MEM:term->(term)list->bool) (gi:term) (gargs:(term)list) /\
          ((Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
           (gi:term) \/
           (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
           (gi:term))) \/
     (!(fi:term).
          (MEM:term->(term)list->bool) (fi:term) (fargs:(term)list)
          ==> (fi:term) <<
              (Fn:num->(term)list->term) (g:num) (gargs:(term)list)) /\
     (((f:num) < (g:num) \/
       (f:num) = (g:num) /\
       (LENGTH:(term)list->num) (fargs:(term)list) <
       (LENGTH:(term)list->num) (gargs:(term)list)) \/
      (f:num) = (g:num) /\
      (LEX:(term->term->bool)->(term)list->(term)list->bool)
      ((<<):term->term->bool)
      (fargs:(term)list)
      (gargs:(term)list))) [15]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [TAUT (parse_term "(a /\\ b) /\\ c <=> ~(a /\\ b ==> ~c)")]),14;
    ((?(fs:num) (sargs:(term)list) (ft:num) (targs:(term)list) (si:term).
          ((f:num) = (ft:num) /\
           (fargs:(term)list) = (targs:(term)list)) /\
          ((g:num) = (fs:num) /\
           (gargs:(term)list) = (sargs:(term)list)) /\
          (MEM:term->(term)list->bool) (si:term) (sargs:(term)list) /\
          ((Fn:num->(term)list->term) (ft:num) (targs:(term)list) <<
           (si:term) \/
           (si:term) =
           (Fn:num->(term)list->term) (ft:num) (targs:(term)list))) \/
     (?(fs:num) (ft:num) (sargs:(term)list) (targs:(term)list).
          ((f:num) = (ft:num) /\
           (fargs:(term)list) = (targs:(term)list)) /\
          ((g:num) = (fs:num) /\
           (gargs:(term)list) = (sargs:(term)list)) /\
          ((ft:num) < (fs:num) \/
           (fs:num) = (ft:num) /\
           (LENGTH:(term)list->num) (targs:(term)list) <
           (LENGTH:(term)list->num) (sargs:(term)list)) /\
          (!(x:term).
               (MEM:term->(term)list->bool) (x:term) (targs:(term)list)
               ==> (x:term) <<
                   (Fn:num->(term)list->term) (fs:num)
                   (sargs:(term)list))) \/
     (?(f':num) (sargs:(term)list) (targs:(term)list).
          ((f:num) = (f':num) /\
           (fargs:(term)list) = (targs:(term)list)) /\
          ((g:num) = (f':num) /\
           (gargs:(term)list) = (sargs:(term)list)) /\
          (!(x:term).
               (MEM:term->(term)list->bool) (x:term) (targs:(term)list)
               ==> (x:term) <<
                   (Fn:num->(term)list->term) (f':num)
                   (sargs:(term)list)) /\
          (LEX:(term->term->bool)->(term)list->(term)list->bool)
          ((<<):term->term->bool)
          (targs:(term)list)
          (sargs:(term)list))) =
    ((?(gi:term).
          (MEM:term->(term)list->bool) (gi:term) (gargs:(term)list) /\
          ((Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
           (gi:term) \/
           (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
           (gi:term))) \/
     (!(fi:term).
          (MEM:term->(term)list->bool) (fi:term) (fargs:(term)list)
          ==> (fi:term) <<
              (Fn:num->(term)list->term) (g:num) (gargs:(term)list)) /\
     (((f:num) < (g:num) \/
       (f:num) = (g:num) /\
       (LENGTH:(term)list->num) (fargs:(term)list) <
       (LENGTH:(term)list->num) (gargs:(term)list)) \/
      (f:num) = (g:num) /\
      (LEX:(term->term->bool)->(term)list->(term)list->bool)
      ((<<):term->term->bool)
      (fargs:(term)list)
      (gargs:(term)list))) [16]
      by MIZ3_HOL_BRANCHES [] 1 (TRY (CONV_TAC (LAND_CONV (ONCE_DEPTH_CONV SYM_CONV)))),15;
    ((?(x:num).
          (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
          (V:num->term) (x:num) /\
          (x:num) IN
          (FVT:term->num->bool)
          ((Fn:num->(term)list->term) (g:num) (gargs:(term)list)) /\
          ~((Fn:num->(term)list->term) (g:num) (gargs:(term)list) =
            (V:num->term) (x:num))) \/
     (?(fs:num) (sargs:(term)list) (ft:num) (targs:(term)list) (si:term).
          (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
          (Fn:num->(term)list->term) (ft:num) (targs:(term)list) /\
          (Fn:num->(term)list->term) (g:num) (gargs:(term)list) =
          (Fn:num->(term)list->term) (fs:num) (sargs:(term)list) /\
          (MEM:term->(term)list->bool) (si:term) (sargs:(term)list) /\
          ((Fn:num->(term)list->term) (ft:num) (targs:(term)list) <<
           (si:term) \/
           (si:term) =
           (Fn:num->(term)list->term) (ft:num) (targs:(term)list))) \/
     (?(fs:num) (ft:num) (sargs:(term)list) (targs:(term)list).
          (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
          (Fn:num->(term)list->term) (ft:num) (targs:(term)list) /\
          (Fn:num->(term)list->term) (g:num) (gargs:(term)list) =
          (Fn:num->(term)list->term) (fs:num) (sargs:(term)list) /\
          ((fs:num) > (ft:num) \/
           (fs:num) = (ft:num) /\
           (LENGTH:(term)list->num) (sargs:(term)list) >
           (LENGTH:(term)list->num) (targs:(term)list)) /\
          (ALL:(term->bool)->(term)list->bool)
          (\(ti:term).
               (ti:term) <<
               (Fn:num->(term)list->term) (fs:num) (sargs:(term)list))
          (targs:(term)list)) \/
     (?(f':num) (sargs:(term)list) (targs:(term)list).
          (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
          (Fn:num->(term)list->term) (f':num) (targs:(term)list) /\
          (Fn:num->(term)list->term) (g:num) (gargs:(term)list) =
          (Fn:num->(term)list->term) (f':num) (sargs:(term)list) /\
          (ALL:(term->bool)->(term)list->bool)
          (\(ti:term).
               (ti:term) <<
               (Fn:num->(term)list->term) (f':num) (sargs:(term)list))
          (targs:(term)list) /\
          (LEX:(term->term->bool)->(term)list->(term)list->bool)
          ((<<):term->term->bool)
          (targs:(term)list)
          (sargs:(term)list))) =
    ((?(gi:term).
          (MEM:term->(term)list->bool) (gi:term) (gargs:(term)list) /\
          ((Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
           (gi:term) \/
           (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
           (gi:term))) \/
     (!(fi:term).
          (MEM:term->(term)list->bool) (fi:term) (fargs:(term)list)
          ==> (fi:term) <<
              (Fn:num->(term)list->term) (g:num) (gargs:(term)list)) /\
     (((f:num) < (g:num) \/
       (f:num) = (g:num) /\
       (LENGTH:(term)list->num) (fargs:(term)list) <
       (LENGTH:(term)list->num) (gargs:(term)list)) \/
      (f:num) = (g:num) /\
      (LEX:(term->term->bool)->(term)list->(term)list->bool)
      ((<<):term->term->bool)
      (fargs:(term)list)
      (gargs:(term)list))) [17]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [term_DISTINCT; term_INJ; FVT; IN_SING; GSYM ALL_MEM; GT]),16;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [lpo_CASES]),17;
  !(f:num) (fargs:(term)list) (g:num) (gargs:(term)list).
      ((Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
       (Fn:num->(term)list->term) (g:num) (gargs:(term)list)) =
      ((?(gi:term).
            (MEM:term->(term)list->bool) (gi:term) (gargs:(term)list) /\
            ((Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
             (gi:term) \/
             (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
             (gi:term))) \/
       (!(fi:term).
            (MEM:term->(term)list->bool) (fi:term) (fargs:(term)list)
            ==> (fi:term) <<
                (Fn:num->(term)list->term) (g:num) (gargs:(term)list)) /\
       (((f:num) < (g:num) \/
         (f:num) = (g:num) /\
         (LENGTH:(term)list->num) (fargs:(term)list) <
         (LENGTH:(term)list->num) (gargs:(term)list)) \/
        (f:num) = (g:num) /\
        (LEX:(term->term->bool)->(term)list->(term)list->bool)
        ((<<):term->term->bool)
        (fargs:(term)list)
        (gargs:(term)list))) [18]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),10;
qed by MIZ3_HOL_BRANCHES [] 3 (REPEAT CONJ_TAC),2,9,18;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* LPO does not introduce new variables.                                     *)
(* ------------------------------------------------------------------------- *)

let LPO_FVT = Miz3_inline.prove
 (`!s t. s << t ==> FVT(s) SUBSET FVT(t)`,
  ("@binding:Logic/lpo.ml:445:4:LPO_FVT:0", {miz|!(s:term) (t:term).
    (s:term) << (t:term)
    ==> (FVT:term->num->bool) (s:term) SUBSET
        (FVT:term->num->bool) (t:term) [1]
proof
  !(x:num) (s:term).
      (x:num) IN (FVT:term->num->bool) (s:term) /\
      ~((s:term) = (V:num->term) (x:num))
      ==> (FVT:term->num->bool) ((V:num->term) (x:num)) SUBSET
          (FVT:term->num->bool) (s:term) [2]
  proof
    let x be num;
    let s be term;
    (x:num) IN (FVT:term->num->bool) (s:term) /\
    ~((s:term) = (V:num->term) (x:num))
    ==> (FVT:term->num->bool) ((V:num->term) (x:num)) SUBSET
    (FVT:term->num->bool) (s:term) [3]
      by SIMP_TAC
  [FVT; SUBSET; IN_SING; IN_LIST_UNION; GSYM EX_MEM; GSYM ALL_MEM; MEM_MAP];
  qed by MIZ3_HOL_BRANCHES [] 1 (ALL_TAC),3;
  !(si:term) (ft:num) (fs:num) (targs:(term)list) (sargs:(term)list).
      (MEM:term->(term)list->bool) (si:term) (sargs:(term)list) /\
      ((FVT:term->num->bool)
       ((Fn:num->(term)list->term) (ft:num) (targs:(term)list)) SUBSET
       (FVT:term->num->bool) (si:term) \/
       (si:term) =
       (Fn:num->(term)list->term) (ft:num) (targs:(term)list))
      ==> (FVT:term->num->bool)
          ((Fn:num->(term)list->term) (ft:num) (targs:(term)list)) SUBSET
          (FVT:term->num->bool)
          ((Fn:num->(term)list->term) (fs:num) (sargs:(term)list)) [4]
  proof
    let si be term;
    let ft fs be num;
    let targs sargs be (term)list;
    !(t:term).
      (MEM:term->(term)list->bool) (si:term) (sargs:(term)list) /\
      ((!(x:num).
            (x:num) IN (FVT:term->num->bool) (t:term)
            ==> (x:num) IN (FVT:term->num->bool) (si:term)) \/
       (si:term) = (t:term))
      ==> (!(x:num).
               (x:num) IN (FVT:term->num->bool) (t:term)
               ==> (?(x':num->bool).
                        (x:num) IN (x':num->bool) /\
                        (?(x:term).
                             (MEM:term->(term)list->bool) (x:term)
                             (sargs:(term)list) /\
                             (x':num->bool) =
                             (FVT:term->num->bool) (x:term)))) [5]
      from MESON_TAC [];
    !(t:term).
        (MEM:term->(term)list->bool) (si:term) (sargs:(term)list) /\
        ((FVT:term->num->bool) (t:term) SUBSET
         (FVT:term->num->bool) (si:term) \/
         (si:term) = (t:term))
        ==> (FVT:term->num->bool) (t:term) SUBSET
            (FVT:term->num->bool)
            ((Fn:num->(term)list->term) (fs:num) (sargs:(term)list)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [FVT; SUBSET; IN_SING; IN_LIST_UNION; GSYM EX_MEM; GSYM ALL_MEM; MEM_MAP]),5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (SPEC_TAC ((parse_term "Fn ft targs"), (parse_term "t:term"))),6;
  !(fs:num) (sargs:(term)list) (ft:num) (targs:(term)list) (si:term).
      (MEM:term->(term)list->bool) (si:term) (sargs:(term)list) /\
      ((FVT:term->num->bool)
       ((Fn:num->(term)list->term) (ft:num) (targs:(term)list)) SUBSET
       (FVT:term->num->bool) (si:term) \/
       (si:term) =
       (Fn:num->(term)list->term) (ft:num) (targs:(term)list))
      ==> (FVT:term->num->bool)
          ((Fn:num->(term)list->term) (ft:num) (targs:(term)list)) SUBSET
          (FVT:term->num->bool)
          ((Fn:num->(term)list->term) (fs:num) (sargs:(term)list)) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),4;
  !(ft:num) (fs:num) (targs:(term)list) (sargs:(term)list).
      ((fs:num) > (ft:num) \/
       (fs:num) = (ft:num) /\
       (LENGTH:(term)list->num) (sargs:(term)list) >
       (LENGTH:(term)list->num) (targs:(term)list)) /\
      (ALL:(term->bool)->(term)list->bool)
      (\(ti:term).
           (FVT:term->num->bool) (ti:term) SUBSET
           (FVT:term->num->bool)
           ((Fn:num->(term)list->term) (fs:num) (sargs:(term)list)))
      (targs:(term)list)
      ==> (FVT:term->num->bool)
          ((Fn:num->(term)list->term) (ft:num) (targs:(term)list)) SUBSET
          (FVT:term->num->bool)
          ((Fn:num->(term)list->term) (fs:num) (sargs:(term)list)) [8]
  proof
    let ft fs be num;
    let targs sargs be (term)list;
    ((fs:num) > (ft:num) \/
    (fs:num) = (ft:num) /\
    (LENGTH:(term)list->num) (sargs:(term)list) >
    (LENGTH:(term)list->num) (targs:(term)list)) /\
    (!(x:term).
       (MEM:term->(term)list->bool) (x:term) (targs:(term)list)
       ==> (!(x':num).
                (x':num) IN (FVT:term->num->bool) (x:term)
                ==> (?(x:num->bool).
                         (x':num) IN (x:num->bool) /\
                         (?(x':term).
                              (MEM:term->(term)list->bool) (x':term)
                              (sargs:(term)list) /\
                              (x:num->bool) =
                              (FVT:term->num->bool) (x':term)))))
    ==> (!(x:num).
           (?(x':num->bool).
                (x:num) IN (x':num->bool) /\
                (?(x:term).
                     (MEM:term->(term)list->bool) (x:term)
                     (targs:(term)list) /\
                     (x':num->bool) = (FVT:term->num->bool) (x:term)))
           ==> (?(x':num->bool).
                    (x:num) IN (x':num->bool) /\
                    (?(x:term).
                         (MEM:term->(term)list->bool) (x:term)
                         (sargs:(term)list) /\
                         (x':num->bool) =
                         (FVT:term->num->bool) (x:term)))) [9]
      from MESON_TAC [];
    ((fs:num) > (ft:num) \/
     (fs:num) = (ft:num) /\
     (LENGTH:(term)list->num) (sargs:(term)list) >
     (LENGTH:(term)list->num) (targs:(term)list)) /\
    (ALL:(term->bool)->(term)list->bool)
    (\(ti:term).
         (FVT:term->num->bool) (ti:term) SUBSET
         (FVT:term->num->bool)
         ((Fn:num->(term)list->term) (fs:num) (sargs:(term)list)))
    (targs:(term)list)
    ==> (FVT:term->num->bool)
        ((Fn:num->(term)list->term) (ft:num) (targs:(term)list)) SUBSET
        (FVT:term->num->bool)
        ((Fn:num->(term)list->term) (fs:num) (sargs:(term)list)) [10]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [FVT; SUBSET; IN_SING; IN_LIST_UNION; GSYM EX_MEM; GSYM ALL_MEM; MEM_MAP]),9;
  qed by MIZ3_HOL_BRANCHES [] 1 (ALL_TAC),10;
  !(fs:num) (ft:num) (sargs:(term)list) (targs:(term)list).
      ((fs:num) > (ft:num) \/
       (fs:num) = (ft:num) /\
       (LENGTH:(term)list->num) (sargs:(term)list) >
       (LENGTH:(term)list->num) (targs:(term)list)) /\
      (ALL:(term->bool)->(term)list->bool)
      (\(ti:term).
           (FVT:term->num->bool) (ti:term) SUBSET
           (FVT:term->num->bool)
           ((Fn:num->(term)list->term) (fs:num) (sargs:(term)list)))
      (targs:(term)list)
      ==> (FVT:term->num->bool)
          ((Fn:num->(term)list->term) (ft:num) (targs:(term)list)) SUBSET
          (FVT:term->num->bool)
          ((Fn:num->(term)list->term) (fs:num) (sargs:(term)list)) [11]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),8;
  !(targs:(term)list) (sargs:(term)list) (f:num).
      (ALL:(term->bool)->(term)list->bool)
      (\(ti:term).
           (FVT:term->num->bool) (ti:term) SUBSET
           (FVT:term->num->bool)
           ((Fn:num->(term)list->term) (f:num) (sargs:(term)list)))
      (targs:(term)list) /\
      (LEX:(term->term->bool)->(term)list->(term)list->bool)
      (\(s:term) (t:term).
           (FVT:term->num->bool) (s:term) SUBSET
           (FVT:term->num->bool) (t:term))
      (targs:(term)list)
      (sargs:(term)list)
      ==> (FVT:term->num->bool)
          ((Fn:num->(term)list->term) (f:num) (targs:(term)list)) SUBSET
          (FVT:term->num->bool)
          ((Fn:num->(term)list->term) (f:num) (sargs:(term)list)) [12]
  proof
    let targs sargs be (term)list;
    let f be num;
    (!(x:term).
       (MEM:term->(term)list->bool) (x:term) (targs:(term)list)
       ==> (!(x':num).
                (x':num) IN (FVT:term->num->bool) (x:term)
                ==> (?(x:num->bool).
                         (x':num) IN (x:num->bool) /\
                         (?(x':term).
                              (MEM:term->(term)list->bool) (x':term)
                              (sargs:(term)list) /\
                              (x:num->bool) =
                              (FVT:term->num->bool) (x':term))))) /\
    (LEX:(term->term->bool)->(term)list->(term)list->bool)
    (\(s:term) (t:term).
       !(x:num).
           (x:num) IN (FVT:term->num->bool) (s:term)
           ==> (x:num) IN (FVT:term->num->bool) (t:term))
    (targs:(term)list)
    (sargs:(term)list)
    ==> (!(x:num).
           (?(x':num->bool).
                (x:num) IN (x':num->bool) /\
                (?(x:term).
                     (MEM:term->(term)list->bool) (x:term)
                     (targs:(term)list) /\
                     (x':num->bool) = (FVT:term->num->bool) (x:term)))
           ==> (?(x':num->bool).
                    (x:num) IN (x':num->bool) /\
                    (?(x:term).
                         (MEM:term->(term)list->bool) (x:term)
                         (sargs:(term)list) /\
                         (x':num->bool) =
                         (FVT:term->num->bool) (x:term)))) [13]
      from MESON_TAC [];
    (ALL:(term->bool)->(term)list->bool)
    (\(ti:term).
         (FVT:term->num->bool) (ti:term) SUBSET
         (FVT:term->num->bool)
         ((Fn:num->(term)list->term) (f:num) (sargs:(term)list)))
    (targs:(term)list) /\
    (LEX:(term->term->bool)->(term)list->(term)list->bool)
    (\(s:term) (t:term).
         (FVT:term->num->bool) (s:term) SUBSET
         (FVT:term->num->bool) (t:term))
    (targs:(term)list)
    (sargs:(term)list)
    ==> (FVT:term->num->bool)
        ((Fn:num->(term)list->term) (f:num) (targs:(term)list)) SUBSET
        (FVT:term->num->bool)
        ((Fn:num->(term)list->term) (f:num) (sargs:(term)list)) [14]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC
  [FVT; SUBSET; IN_SING; IN_LIST_UNION; GSYM EX_MEM; GSYM ALL_MEM; MEM_MAP]),13;
  qed by MIZ3_HOL_BRANCHES [] 1 (ALL_TAC),14;
  !(f:num) (sargs:(term)list) (targs:(term)list).
      (ALL:(term->bool)->(term)list->bool)
      (\(ti:term).
           (FVT:term->num->bool) (ti:term) SUBSET
           (FVT:term->num->bool)
           ((Fn:num->(term)list->term) (f:num) (sargs:(term)list)))
      (targs:(term)list) /\
      (LEX:(term->term->bool)->(term)list->(term)list->bool)
      (\(s:term) (t:term).
           (FVT:term->num->bool) (s:term) SUBSET
           (FVT:term->num->bool) (t:term))
      (targs:(term)list)
      (sargs:(term)list)
      ==> (FVT:term->num->bool)
          ((Fn:num->(term)list->term) (f:num) (targs:(term)list)) SUBSET
          (FVT:term->num->bool)
          ((Fn:num->(term)list->term) (f:num) (sargs:(term)list)) [15]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),12;
  (!(x:num) (s:term).
       (x:num) IN (FVT:term->num->bool) (s:term) /\
       ~((s:term) = (V:num->term) (x:num))
       ==> (FVT:term->num->bool) ((V:num->term) (x:num)) SUBSET
           (FVT:term->num->bool) (s:term)) /\
  (!(fs:num) (sargs:(term)list) (ft:num) (targs:(term)list) (si:term).
       (MEM:term->(term)list->bool) (si:term) (sargs:(term)list) /\
       ((FVT:term->num->bool)
        ((Fn:num->(term)list->term) (ft:num) (targs:(term)list)) SUBSET
        (FVT:term->num->bool) (si:term) \/
        (si:term) =
        (Fn:num->(term)list->term) (ft:num) (targs:(term)list))
       ==> (FVT:term->num->bool)
           ((Fn:num->(term)list->term) (ft:num) (targs:(term)list)) SUBSET
           (FVT:term->num->bool)
           ((Fn:num->(term)list->term) (fs:num) (sargs:(term)list))) /\
  (!(fs:num) (ft:num) (sargs:(term)list) (targs:(term)list).
       ((fs:num) > (ft:num) \/
        (fs:num) = (ft:num) /\
        (LENGTH:(term)list->num) (sargs:(term)list) >
        (LENGTH:(term)list->num) (targs:(term)list)) /\
       (ALL:(term->bool)->(term)list->bool)
       (\(ti:term).
            (FVT:term->num->bool) (ti:term) SUBSET
            (FVT:term->num->bool)
            ((Fn:num->(term)list->term) (fs:num) (sargs:(term)list)))
       (targs:(term)list)
       ==> (FVT:term->num->bool)
           ((Fn:num->(term)list->term) (ft:num) (targs:(term)list)) SUBSET
           (FVT:term->num->bool)
           ((Fn:num->(term)list->term) (fs:num) (sargs:(term)list))) /\
  (!(f:num) (sargs:(term)list) (targs:(term)list).
       (ALL:(term->bool)->(term)list->bool)
       (\(ti:term).
            (FVT:term->num->bool) (ti:term) SUBSET
            (FVT:term->num->bool)
            ((Fn:num->(term)list->term) (f:num) (sargs:(term)list)))
       (targs:(term)list) /\
       (LEX:(term->term->bool)->(term)list->(term)list->bool)
       (\(s:term) (t:term).
            (FVT:term->num->bool) (s:term) SUBSET
            (FVT:term->num->bool) (t:term))
       (targs:(term)list)
       (sargs:(term)list)
       ==> (FVT:term->num->bool)
           ((Fn:num->(term)list->term) (f:num) (targs:(term)list)) SUBSET
           (FVT:term->num->bool)
           ((Fn:num->(term)list->term) (f:num) (sargs:(term)list))) [16]
    by MIZ3_HOL_BRANCHES [] 4 (REPEAT CONJ_TAC),2,7,11,15;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC lpo_INDUCT),16;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* LPO is transitive (quite a tedious proof; follows Baader & Nipkow).       *)
(* ------------------------------------------------------------------------- *)

let LPO_TRANS_INDUCT = Miz3_inline.prove
 (`!n r s t.
        (termsize r + termsize s + termsize t = n) /\ t << s /\ s << r
        ==> t << r`,
  ("@binding:Logic/lpo.ml:457:4:LPO_TRANS_INDUCT:0", {miz|!(n:num) (r:term) (s:term) 
    (t:term).
    (termsize:term->num) (r:term) +
    (termsize:term->num) (s:term) +
    (termsize:term->num) (t:term) =
    (n:num) /\
    (t:term) << (s:term) /\
    (s:term) << (r:term)
    ==> (t:term) << (r:term) [1]
proof
  !(n:num).
      (!(m:num).
           (m:num) < (n:num)
           ==> (!(r:term) 
                    (s:term) 
                    (t:term).
                    (termsize:term->num) (r:term) +
                    (termsize:term->num) (s:term) +
                    (termsize:term->num) (t:term) =
                    (m:num) /\
                    (t:term) << (s:term) /\
                    (s:term) << (r:term)
                    ==> (t:term) << (r:term)))
      ==> (!(r:term) (s:term) 
               (t:term).
               (termsize:term->num) (r:term) +
               (termsize:term->num) (s:term) +
               (termsize:term->num) (t:term) =
               (n:num) /\
               (t:term) << (s:term) /\
               (s:term) << (r:term)
               ==> (t:term) << (r:term)) [2]
  proof
    let n be num;
    (!(m:num).
         (m:num) < (n:num)
         ==> (!(r:term) (s:term) 
                  (t:term).
                  (termsize:term->num) (r:term) +
                  (termsize:term->num) (s:term) +
                  (termsize:term->num) (t:term) =
                  (m:num) /\
                  (t:term) << (s:term) /\
                  (s:term) << (r:term)
                  ==> (t:term) << (r:term)))
    ==> (!(r:term) (s:term) 
             (t:term).
             (termsize:term->num) (r:term) +
             (termsize:term->num) (s:term) +
             (termsize:term->num) (t:term) =
             (n:num) /\
             (t:term) << (s:term) /\
             (s:term) << (r:term)
             ==> (t:term) << (r:term)) [3]
    proof
      assume !(m:num).
                 (m:num) < (n:num)
                 ==> (!(r:term) (s:term) 
                          (t:term).
                          (termsize:term->num) (r:term) +
                          (termsize:term->num) (s:term) +
                          (termsize:term->num) (t:term) =
                          (m:num) /\
                          (t:term) << (s:term) /\
                          (s:term) << (r:term)
                          ==> (t:term) << (r:term)) [4];
      !(s:term) (t:term) (r:term).
          (termsize:term->num) (r:term) +
          (termsize:term->num) (s:term) +
          (termsize:term->num) (t:term) =
          (n:num) /\
          (t:term) << (s:term) /\
          (s:term) << (r:term)
          ==> (t:term) << (r:term) [5]
      proof
        let s t r be term;
        !(x:num).
            (termsize:term->num) (r:term) +
            (termsize:term->num) (s:term) +
            (termsize:term->num) ((V:num->term) (x:num)) =
            (n:num) /\
            (V:num->term) (x:num) << (s:term) /\
            (s:term) << (r:term)
            ==> (V:num->term) (x:num) << (r:term) [6]
        proof
          let x be num;
          (s:term) << (r:term)
          ==> (V:num->term) (x:num) << (s:term)
          ==> (termsize:term->num) (r:term) +
              (termsize:term->num) (s:term) +
              (termsize:term->num) ((V:num->term) (x:num)) =
              (n:num)
          ==> (V:num->term) (x:num) << (r:term) [7]
          proof
            assume (s:term) << (r:term) [8];
            assume (V:num->term) (x:num) << (s:term) [9];
            assume (termsize:term->num) (r:term) +
                   (termsize:term->num) (s:term) +
                   (termsize:term->num) ((V:num->term) (x:num)) =
                   (n:num) [10];
            (!(x:num).
                 (x:num) IN (FVT:term->num->bool) (s:term)
                 ==> (x:num) IN (FVT:term->num->bool) (r:term))
            ==> (!(x':num).
                     (x':num) = (x:num)
                     ==> (x':num) IN (FVT:term->num->bool) (s:term))
            ==> (x:num) IN (FVT:term->num->bool) (r:term) [11]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC []),4,10,9,8;
            (FVT:term->num->bool) (s:term) SUBSET
            (FVT:term->num->bool) (r:term)
            ==> (FVT:term->num->bool) ((V:num->term) (x:num)) SUBSET
                (FVT:term->num->bool) (s:term)
            ==> (x:num) IN (FVT:term->num->bool) (r:term) [12]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [FVT; SUBSET; IN_SING]),4,10,9,8,11;
            (FVT:term->num->bool) ((V:num->term) (x:num)) SUBSET
            (FVT:term->num->bool) (s:term)
            ==> (x:num) IN (FVT:term->num->bool) (r:term) [13]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (MATCH_MP LPO_FVT (ASSUME (parse_term "s << r")))),4,10,9,8,12;
            (x:num) IN (FVT:term->num->bool) (r:term) [14]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC (MATCH_MP LPO_FVT (ASSUME (parse_term "V x << s")))),4,10,9,8,13;
            ~((r:term) = (V:num->term) (x:num)) [15]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [LPO_CASES]),4,10,9,8;
            (x:num) IN (FVT:term->num->bool) (r:term) /\
            ~((r:term) = (V:num->term) (x:num)) [16]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (CONJ_TAC),4,10,9,8,14,15;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC (el 0 (CONJUNCTS lpo_RULES))),4,10,9,8,16;
        qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,7;
        (?(v:num). (t:term) = (V:num->term) (v:num))
        ==> (termsize:term->num) (r:term) +
            (termsize:term->num) (s:term) +
            (termsize:term->num) (t:term) =
            (n:num) /\
            (t:term) << (s:term) /\
            (s:term) << (r:term)
        ==> (t:term) << (r:term) [17]
          by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (X_CHOOSE_THEN (parse_term "x:num") SUBST_ALL_TAC)),4,6;
        !(h:num) (ts:(term)list).
            (termsize:term->num) (r:term) +
            (termsize:term->num) (s:term) +
            (termsize:term->num)
            ((Fn:num->(term)list->term) (h:num) (ts:(term)list)) =
            (n:num) /\
            (Fn:num->(term)list->term) (h:num) (ts:(term)list) <<
            (s:term) /\
            (s:term) << (r:term)
            ==> (Fn:num->(term)list->term) (h:num) (ts:(term)list) <<
                (r:term) [18]
        proof
          let h be num;
          let ts be (term)list;
          (!(m:num).
               (m:num) <
               (termsize:term->num) (r:term) +
               (termsize:term->num) (s:term) +
               (termsize:term->num)
               ((Fn:num->(term)list->term) (h:num) (ts:(term)list))
               ==> (!(r:term) (s:term) 
                        (t:term).
                        (termsize:term->num) (r:term) +
                        (termsize:term->num) (s:term) +
                        (termsize:term->num) (t:term) =
                        (m:num) /\
                        (t:term) << (s:term) /\
                        (s:term) << (r:term)
                        ==> (t:term) << (r:term)))
          ==> (Fn:num->(term)list->term) (h:num) (ts:(term)list) <<
              (s:term) /\
              (s:term) << (r:term)
          ==> (Fn:num->(term)list->term) (h:num) (ts:(term)list) <<
              (r:term) [19]
          proof
            assume !(m:num).
                       (m:num) <
                       (termsize:term->num) (r:term) +
                       (termsize:term->num) (s:term) +
                       (termsize:term->num)
                       ((Fn:num->(term)list->term) (h:num)
                       (ts:(term)list))
                       ==> (!(r:term) (s:term) 
                                (t:term).
                                (termsize:term->num) (r:term) +
                                (termsize:term->num) (s:term) +
                                (termsize:term->num) (t:term) =
                                (m:num) /\
                                (t:term) << (s:term) /\
                                (s:term) << (r:term)
                                ==> (t:term) << (r:term)) [20];
            (?(v:num). (r:term) = (V:num->term) (v:num))
            ==> (Fn:num->(term)list->term) (h:num) (ts:(term)list) <<
                (s:term) /\
                (s:term) << (r:term)
            ==> (Fn:num->(term)list->term) (h:num) (ts:(term)list) <<
                (r:term) [21]
              by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [LPO_CASES]),20;
            !(f:num) (rs:(term)list).
                (!(m:num).
                     (m:num) <
                     (termsize:term->num)
                     ((Fn:num->(term)list->term) (f:num)
                     (rs:(term)list)) +
                     (termsize:term->num) (s:term) +
                     (termsize:term->num)
                     ((Fn:num->(term)list->term) (h:num)
                     (ts:(term)list))
                     ==> (!(r:term) 
                              (s:term) 
                              (t:term).
                              (termsize:term->num) (r:term) +
                              (termsize:term->num) (s:term) +
                              (termsize:term->num) (t:term) =
                              (m:num) /\
                              (t:term) << (s:term) /\
                              (s:term) << (r:term)
                              ==> (t:term) << (r:term)))
                ==> (Fn:num->(term)list->term) (h:num) (ts:(term)list) <<
                    (s:term) /\
                    (s:term) <<
                    (Fn:num->(term)list->term) (f:num) (rs:(term)list)
                ==> (Fn:num->(term)list->term) (h:num) (ts:(term)list) <<
                    (Fn:num->(term)list->term) (f:num) (rs:(term)list) [22]
            proof
              let f be num;
              let rs be (term)list;
              assume !(m:num).
                         (m:num) <
                         (termsize:term->num)
                         ((Fn:num->(term)list->term) (f:num)
                         (rs:(term)list)) +
                         (termsize:term->num) (s:term) +
                         (termsize:term->num)
                         ((Fn:num->(term)list->term) (h:num)
                         (ts:(term)list))
                         ==> (!(r:term) (s:term) 
                                  (t:term).
                                  (termsize:term->num) (r:term) +
                                  (termsize:term->num) (s:term) +
                                  (termsize:term->num) (t:term) =
                                  (m:num) /\
                                  (t:term) << (s:term) /\
                                  (s:term) << (r:term)
                                  ==> (t:term) << (r:term)) [23];
              (?(v:num). (s:term) = (V:num->term) (v:num))
              ==> (Fn:num->(term)list->term) (h:num) (ts:(term)list) <<
                  (s:term) /\
                  (s:term) <<
                  (Fn:num->(term)list->term) (f:num) (rs:(term)list)
              ==> (Fn:num->(term)list->term) (h:num) (ts:(term)list) <<
                  (Fn:num->(term)list->term) (f:num) (rs:(term)list) [24]
                by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [LPO_CASES]),23;
              !(g:num) (ss:(term)list).
                  (!(m:num).
                       (m:num) <
                       (termsize:term->num)
                       ((Fn:num->(term)list->term) (f:num)
                       (rs:(term)list)) +
                       (termsize:term->num)
                       ((Fn:num->(term)list->term) (g:num)
                       (ss:(term)list)) +
                       (termsize:term->num)
                       ((Fn:num->(term)list->term) (h:num)
                       (ts:(term)list))
                       ==> (!(r:term) 
                                (s:term) 
                                (t:term).
                                (termsize:term->num) (r:term) +
                                (termsize:term->num) (s:term) +
                                (termsize:term->num) (t:term) =
                                (m:num) /\
                                (t:term) << (s:term) /\
                                (s:term) << (r:term)
                                ==> (t:term) << (r:term)))
                  ==> (Fn:num->(term)list->term) (h:num)
                      (ts:(term)list) <<
                      (Fn:num->(term)list->term) (g:num)
                      (ss:(term)list) /\
                      (Fn:num->(term)list->term) (g:num)
                      (ss:(term)list) <<
                      (Fn:num->(term)list->term) (f:num)
                      (rs:(term)list)
                  ==> (Fn:num->(term)list->term) (h:num)
                      (ts:(term)list) <<
                      (Fn:num->(term)list->term) (f:num)
                      (rs:(term)list) [25]
              proof
                let g be num;
                let ss be (term)list;
                assume !(m:num).
                           (m:num) <
                           (termsize:term->num)
                           ((Fn:num->(term)list->term) (f:num)
                           (rs:(term)list)) +
                           (termsize:term->num)
                           ((Fn:num->(term)list->term) (g:num)
                           (ss:(term)list)) +
                           (termsize:term->num)
                           ((Fn:num->(term)list->term) (h:num)
                           (ts:(term)list))
                           ==> (!(r:term) (s:term) 
                                    (t:term).
                                    (termsize:term->num) (r:term) +
                                    (termsize:term->num) (s:term) +
                                    (termsize:term->num) (t:term) =
                                    (m:num) /\
                                    (t:term) << (s:term) /\
                                    (s:term) << (r:term)
                                    ==> (t:term) << (r:term)) [26];
                (Fn:num->(term)list->term) (g:num) (ss:(term)list) <<
                (Fn:num->(term)list->term) (f:num) (rs:(term)list)
                ==> (Fn:num->(term)list->term) (h:num) (ts:(term)list) <<
                    (Fn:num->(term)list->term) (g:num) (ss:(term)list)
                ==> (Fn:num->(term)list->term) (h:num) (ts:(term)list) <<
                    (Fn:num->(term)list->term) (f:num) (rs:(term)list) [27]
                proof
                  assume (Fn:num->(term)list->term) (g:num)
                         (ss:(term)list) <<
                         (Fn:num->(term)list->term) (f:num)
                         (rs:(term)list) [28];
                  assume (Fn:num->(term)list->term) (h:num)
                         (ts:(term)list) <<
                         (Fn:num->(term)list->term) (g:num)
                         (ss:(term)list) [29];
                  (Fn:num->(term)list->term) (g:num) (ss:(term)list) <<
                  (Fn:num->(term)list->term) (f:num) (rs:(term)list)
                  ==> (Fn:num->(term)list->term) (h:num)
                      (ts:(term)list) <<
                      (Fn:num->(term)list->term) (g:num)
                      (ss:(term)list)
                  ==> (!(m:num) (r:term) 
                           (s:term) (t:term).
                           (m:num) <
                           (termsize:term->num)
                           ((Fn:num->(term)list->term) (f:num)
                           (rs:(term)list)) +
                           (termsize:term->num)
                           ((Fn:num->(term)list->term) (g:num)
                           (ss:(term)list)) +
                           (termsize:term->num)
                           ((Fn:num->(term)list->term) (h:num)
                           (ts:(term)list))
                           ==> (termsize:term->num) (r:term) +
                               (termsize:term->num) (s:term) +
                               (termsize:term->num) (t:term) =
                               (m:num) /\
                               (t:term) << (s:term) /\
                               (s:term) << (r:term)
                           ==> (t:term) << (r:term))
                  ==> (Fn:num->(term)list->term) (h:num)
                      (ts:(term)list) <<
                      (Fn:num->(term)list->term) (f:num)
                      (rs:(term)list) [30]
                  proof
                    assume (Fn:num->(term)list->term) (g:num)
                           (ss:(term)list) <<
                           (Fn:num->(term)list->term) (f:num)
                           (rs:(term)list) [31];
                    assume (Fn:num->(term)list->term) (h:num)
                           (ts:(term)list) <<
                           (Fn:num->(term)list->term) (g:num)
                           (ss:(term)list) [32];
                    assume !(m:num) (r:term) (s:term) 
                               (t:term).
                               (m:num) <
                               (termsize:term->num)
                               ((Fn:num->(term)list->term) (f:num)
                               (rs:(term)list)) +
                               (termsize:term->num)
                               ((Fn:num->(term)list->term) (g:num)
                               (ss:(term)list)) +
                               (termsize:term->num)
                               ((Fn:num->(term)list->term) (h:num)
                               (ts:(term)list))
                               ==> (termsize:term->num) (r:term) +
                                   (termsize:term->num) (s:term) +
                                   (termsize:term->num) (t:term) =
                                   (m:num) /\
                                   (t:term) << (s:term) /\
                                   (s:term) << (r:term)
                               ==> (t:term) << (r:term) [33];
                    (Fn:num->(term)list->term) (g:num) (ss:(term)list) <<
                    (Fn:num->(term)list->term) (f:num) (rs:(term)list)
                    ==> (Fn:num->(term)list->term) (h:num)
                        (ts:(term)list) <<
                        (Fn:num->(term)list->term) (g:num)
                        (ss:(term)list)
                    ==> (!(m:num) (r:term) 
                             (s:term) (t:term).
                             (m:num) <
                             (termsize:term->num)
                             ((Fn:num->(term)list->term) (f:num)
                             (rs:(term)list)) +
                             (termsize:term->num)
                             ((Fn:num->(term)list->term) (g:num)
                             (ss:(term)list)) +
                             (termsize:term->num)
                             ((Fn:num->(term)list->term) (h:num)
                             (ts:(term)list)) /\
                             (termsize:term->num) (r:term) +
                             (termsize:term->num) (s:term) +
                             (termsize:term->num) (t:term) =
                             (m:num) /\
                             (t:term) << (s:term) /\
                             (s:term) << (r:term)
                             ==> (t:term) << (r:term))
                    ==> (Fn:num->(term)list->term) (h:num)
                        (ts:(term)list) <<
                        (Fn:num->(term)list->term) (f:num)
                        (rs:(term)list) [34]
                    proof
                      assume (Fn:num->(term)list->term) (g:num)
                             (ss:(term)list) <<
                             (Fn:num->(term)list->term) (f:num)
                             (rs:(term)list) [35];
                      assume (Fn:num->(term)list->term) (h:num)
                             (ts:(term)list) <<
                             (Fn:num->(term)list->term) (g:num)
                             (ss:(term)list) [36];
                      assume !(m:num) (r:term) (s:term) 
                                 (t:term).
                                 (m:num) <
                                 (termsize:term->num)
                                 ((Fn:num->(term)list->term) (f:num)
                                 (rs:(term)list)) +
                                 (termsize:term->num)
                                 ((Fn:num->(term)list->term) (g:num)
                                 (ss:(term)list)) +
                                 (termsize:term->num)
                                 ((Fn:num->(term)list->term) (h:num)
                                 (ts:(term)list)) /\
                                 (termsize:term->num) (r:term) +
                                 (termsize:term->num) (s:term) +
                                 (termsize:term->num) (t:term) =
                                 (m:num) /\
                                 (t:term) << (s:term) /\
                                 (s:term) << (r:term)
                                 ==> (t:term) << (r:term) [37];
                      (?(ri:term).
                           (MEM:term->(term)list->bool) (ri:term)
                           (rs:(term)list) /\
                           ((Fn:num->(term)list->term) (g:num)
                            (ss:(term)list) <<
                            (ri:term) \/
                            (Fn:num->(term)list->term) (g:num)
                            (ss:(term)list) =
                            (ri:term)))
                      ==> (Fn:num->(term)list->term) (h:num)
                          (ts:(term)list) <<
                          (Fn:num->(term)list->term) (f:num)
                          (rs:(term)list) [38]
                      proof
                        assume ?(ri:term).
                                   (MEM:term->(term)list->bool)
                                   (ri:term)
                                   (rs:(term)list) /\
                                   ((Fn:num->(term)list->term) (g:num)
                                    (ss:(term)list) <<
                                    (ri:term) \/
                                    (Fn:num->(term)list->term) (g:num)
                                    (ss:(term)list) =
                                    (ri:term)) [39];
                        !(ri:term).
                            (Fn:num->(term)list->term) (g:num)
                            (ss:(term)list) <<
                            (ri:term) \/
                            (Fn:num->(term)list->term) (g:num)
                            (ss:(term)list) =
                            (ri:term)
                            ==> (MEM:term->(term)list->bool) (ri:term)
                                (rs:(term)list)
                            ==> (Fn:num->(term)list->term) (h:num)
                                (ts:(term)list) <<
                                (Fn:num->(term)list->term) (f:num)
                                (rs:(term)list) [40]
                        proof
                          let ri be term;
                          assume (Fn:num->(term)list->term) (g:num)
                                 (ss:(term)list) <<
                                 (ri:term) \/
                                 (Fn:num->(term)list->term) (g:num)
                                 (ss:(term)list) =
                                 (ri:term) [41];
                          assume (MEM:term->(term)list->bool) (ri:term)
                                 (rs:(term)list) [42];
                          (Fn:num->(term)list->term) (g:num)
                          (ss:(term)list) <<
                          (ri:term)
                          ==> (Fn:num->(term)list->term) (h:num)
                              (ts:(term)list) <<
                              (ri:term) \/
                              (ri:term) =
                              (Fn:num->(term)list->term) (h:num)
                              (ts:(term)list) [43]
                          proof
                            assume (Fn:num->(term)list->term) (g:num)
                                   (ss:(term)list) <<
                                   (ri:term) [44];
                            (termsize:term->num) (ri:term) <
                            (termsize:term->num)
                            ((Fn:num->(term)list->term) (f:num)
                            (rs:(term)list)) [45]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DESCENDANT_SMALLER),37,36,35,42,44,42;
                            (termsize:term->num) (ri:term) +
                            (termsize:term->num)
                            ((Fn:num->(term)list->term) (g:num)
                            (ss:(term)list)) +
                            (termsize:term->num)
                            ((Fn:num->(term)list->term) (h:num)
                            (ts:(term)list)) <
                            (termsize:term->num)
                            ((Fn:num->(term)list->term) (f:num)
                            (rs:(term)list)) +
                            (termsize:term->num)
                            ((Fn:num->(term)list->term) (g:num)
                            (ss:(term)list)) +
                            (termsize:term->num)
                            ((Fn:num->(term)list->term) (h:num)
                            (ts:(term)list)) /\
                            (termsize:term->num) (ri:term) +
                            (termsize:term->num)
                            ((Fn:num->(term)list->term) (g:num)
                            (ss:(term)list)) +
                            (termsize:term->num)
                            ((Fn:num->(term)list->term) (h:num)
                            (ts:(term)list)) =
                            (termsize:term->num) (ri:term) +
                            (termsize:term->num)
                            ((Fn:num->(term)list->term) (g:num)
                            (ss:(term)list)) +
                            (termsize:term->num)
                            ((Fn:num->(term)list->term) (h:num)
                            (ts:(term)list)) /\
                            (Fn:num->(term)list->term) (h:num)
                            (ts:(term)list) <<
                            (Fn:num->(term)list->term) (g:num)
                            (ss:(term)list) /\
                            (Fn:num->(term)list->term) (g:num)
                            (ss:(term)list) <<
                            (ri:term) [46]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_ADD_RCANCEL]),37,36,35,42,44,45;
                            ?(s:term).
                                (termsize:term->num) (ri:term) +
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (g:num)
                                (ss:(term)list)) +
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (h:num)
                                (ts:(term)list)) <
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (f:num)
                                (rs:(term)list)) +
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (g:num)
                                (ss:(term)list)) +
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (h:num)
                                (ts:(term)list)) /\
                                (termsize:term->num) (ri:term) +
                                (termsize:term->num) (s:term) +
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (h:num)
                                (ts:(term)list)) =
                                (termsize:term->num) (ri:term) +
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (g:num)
                                (ss:(term)list)) +
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (h:num)
                                (ts:(term)list)) /\
                                (Fn:num->(term)list->term) (h:num)
                                (ts:(term)list) <<
                                (s:term) /\
                                (s:term) << (ri:term) [47]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "Fn g ss")),37,36,35,42,44,46;
                            ?(m:num) (s:term).
                                (m:num) <
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (f:num)
                                (rs:(term)list)) +
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (g:num)
                                (ss:(term)list)) +
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (h:num)
                                (ts:(term)list)) /\
                                (termsize:term->num) (ri:term) +
                                (termsize:term->num) (s:term) +
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (h:num)
                                (ts:(term)list)) =
                                (m:num) /\
                                (Fn:num->(term)list->term) (h:num)
                                (ts:(term)list) <<
                                (s:term) /\
                                (s:term) << (ri:term) [48]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC
  (parse_term "termsize ri + termsize(Fn g ss) + termsize (Fn h ts)")),37,36,35,42,44,47;
                            (Fn:num->(term)list->term) (h:num)
                            (ts:(term)list) <<
                            (ri:term) [49]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),37,36,35,42,44,48;
                            (Fn:num->(term)list->term) (h:num)
                            (ts:(term)list) <<
                            (ri:term) \/
                            (ri:term) =
                            (Fn:num->(term)list->term) (h:num)
                            (ts:(term)list) [50]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISJ1_TAC),37,36,35,42,44,49;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),37,36,35,42,44,50;
                          (Fn:num->(term)list->term) (g:num)
                          (ss:(term)list) =
                          (ri:term)
                          ==> (Fn:num->(term)list->term) (h:num)
                              (ts:(term)list) <<
                              (ri:term) \/
                              (ri:term) =
                              (Fn:num->(term)list->term) (h:num)
                              (ts:(term)list) [51]
                          proof
                            assume (Fn:num->(term)list->term) (g:num)
                                   (ss:(term)list) =
                                   (ri:term) [52];
                          qed
                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),37,36,35,42,52;
                          (Fn:num->(term)list->term) (h:num)
                          (ts:(term)list) <<
                          (ri:term) \/
                          (ri:term) =
                          (Fn:num->(term)list->term) (h:num)
                          (ts:(term)list) [53]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM DISJ_CASES_TAC),37,36,35,42,41,43,51;
                          (MEM:term->(term)list->bool) (ri:term)
                          (rs:(term)list) /\
                          ((Fn:num->(term)list->term) (h:num)
                           (ts:(term)list) <<
                           (ri:term) \/
                           (ri:term) =
                           (Fn:num->(term)list->term) (h:num)
                           (ts:(term)list)) [54]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),37,36,35,42,41,53;
                          ?(si:term).
                              (MEM:term->(term)list->bool) (si:term)
                              (rs:(term)list) /\
                              ((Fn:num->(term)list->term) (h:num)
                               (ts:(term)list) <<
                               (si:term) \/
                               (si:term) =
                               (Fn:num->(term)list->term) (h:num)
                               (ts:(term)list)) [55]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "ri:term")),37,36,35,42,41,54;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (el 1 (CONJUNCTS lpo_RULES))),37,36,35,42,41,55;
                      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (X_CHOOSE_THEN (parse_term "ri:term")
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))),37,36,35,39,40;
                      ~(?(ri:term).
                            (MEM:term->(term)list->bool) (ri:term)
                            (rs:(term)list) /\
                            ((Fn:num->(term)list->term) (g:num)
                             (ss:(term)list) <<
                             (ri:term) \/
                             (Fn:num->(term)list->term) (g:num)
                             (ss:(term)list) =
                             (ri:term)))
                      ==> (Fn:num->(term)list->term) (h:num)
                          (ts:(term)list) <<
                          (Fn:num->(term)list->term) (f:num)
                          (rs:(term)list) [56]
                      proof
                        assume ~(?(ri:term).
                                     (MEM:term->(term)list->bool)
                                     (ri:term)
                                     (rs:(term)list) /\
                                     ((Fn:num->(term)list->term)
                                      (g:num)
                                      (ss:(term)list) <<
                                      (ri:term) \/
                                      (Fn:num->(term)list->term)
                                      (g:num)
                                      (ss:(term)list) =
                                      (ri:term))) [57];
                        (?(fs:num) (sargs:(term)list) 
                             (ft:num) (targs:(term)list) 
                             (si:term).
                             ((g:num) = (ft:num) /\
                              (ss:(term)list) = (targs:(term)list)) /\
                             ((f:num) = (fs:num) /\
                              (rs:(term)list) = (sargs:(term)list)) /\
                             (MEM:term->(term)list->bool) (si:term)
                             (sargs:(term)list) /\
                             ((Fn:num->(term)list->term) (ft:num)
                              (targs:(term)list) <<
                              (si:term) \/
                              (si:term) =
                              (Fn:num->(term)list->term) (ft:num)
                              (targs:(term)list))) \/
                        (?(fs:num) (ft:num) (sargs:(term)list) 
                             (targs:(term)list).
                             ((g:num) = (ft:num) /\
                              (ss:(term)list) = (targs:(term)list)) /\
                             ((f:num) = (fs:num) /\
                              (rs:(term)list) = (sargs:(term)list)) /\
                             ((fs:num) > (ft:num) \/
                              (fs:num) = (ft:num) /\
                              (LENGTH:(term)list->num)
                              (sargs:(term)list) >
                              (LENGTH:(term)list->num)
                              (targs:(term)list)) /\
                             (!(x:term).
                                  (MEM:term->(term)list->bool) (x:term)
                                  (targs:(term)list)
                                  ==> (x:term) <<
                                      (Fn:num->(term)list->term)
                                      (fs:num)
                                      (sargs:(term)list))) \/
                        (?(f':num) (sargs:(term)list) 
                             (targs:(term)list).
                             ((g:num) = (f':num) /\
                              (ss:(term)list) = (targs:(term)list)) /\
                             ((f:num) = (f':num) /\
                              (rs:(term)list) = (sargs:(term)list)) /\
                             (!(x:term).
                                  (MEM:term->(term)list->bool) (x:term)
                                  (targs:(term)list)
                                  ==> (x:term) <<
                                      (Fn:num->(term)list->term)
                                      (f':num)
                                      (sargs:(term)list)) /\
                             (LEX:(term->term->bool)->(term)list->(term)list->bool)
                             ((<<):term->term->bool)
                             (targs:(term)list)
                             (sargs:(term)list))
                        ==> (!(si:term).
                                 (MEM:term->(term)list->bool) (si:term)
                                 (ss:(term)list)
                                 ==> (si:term) <<
                                     (Fn:num->(term)list->term) (f:num)
                                     (rs:(term)list)) [58]
                          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC []),37,36,57;
                        (?(x:num).
                             (Fn:num->(term)list->term) (g:num)
                             (ss:(term)list) =
                             (V:num->term) (x:num) /\
                             (x:num) IN
                             (FVT:term->num->bool)
                             ((Fn:num->(term)list->term) (f:num)
                             (rs:(term)list)) /\
                             ~((Fn:num->(term)list->term) (f:num)
                               (rs:(term)list) =
                               (V:num->term) (x:num))) \/
                        (?(fs:num) (sargs:(term)list) 
                             (ft:num) (targs:(term)list) 
                             (si:term).
                             (Fn:num->(term)list->term) (g:num)
                             (ss:(term)list) =
                             (Fn:num->(term)list->term) (ft:num)
                             (targs:(term)list) /\
                             (Fn:num->(term)list->term) (f:num)
                             (rs:(term)list) =
                             (Fn:num->(term)list->term) (fs:num)
                             (sargs:(term)list) /\
                             (MEM:term->(term)list->bool) (si:term)
                             (sargs:(term)list) /\
                             ((Fn:num->(term)list->term) (ft:num)
                              (targs:(term)list) <<
                              (si:term) \/
                              (si:term) =
                              (Fn:num->(term)list->term) (ft:num)
                              (targs:(term)list))) \/
                        (?(fs:num) (ft:num) (sargs:(term)list) 
                             (targs:(term)list).
                             (Fn:num->(term)list->term) (g:num)
                             (ss:(term)list) =
                             (Fn:num->(term)list->term) (ft:num)
                             (targs:(term)list) /\
                             (Fn:num->(term)list->term) (f:num)
                             (rs:(term)list) =
                             (Fn:num->(term)list->term) (fs:num)
                             (sargs:(term)list) /\
                             ((fs:num) > (ft:num) \/
                              (fs:num) = (ft:num) /\
                              (LENGTH:(term)list->num)
                              (sargs:(term)list) >
                              (LENGTH:(term)list->num)
                              (targs:(term)list)) /\
                             (ALL:(term->bool)->(term)list->bool)
                             (\(ti:term).
                                  (ti:term) <<
                                  (Fn:num->(term)list->term) (fs:num)
                                  (sargs:(term)list))
                             (targs:(term)list)) \/
                        (?(f':num) (sargs:(term)list) 
                             (targs:(term)list).
                             (Fn:num->(term)list->term) (g:num)
                             (ss:(term)list) =
                             (Fn:num->(term)list->term) (f':num)
                             (targs:(term)list) /\
                             (Fn:num->(term)list->term) (f:num)
                             (rs:(term)list) =
                             (Fn:num->(term)list->term) (f':num)
                             (sargs:(term)list) /\
                             (ALL:(term->bool)->(term)list->bool)
                             (\(ti:term).
                                  (ti:term) <<
                                  (Fn:num->(term)list->term) (f':num)
                                  (sargs:(term)list))
                             (targs:(term)list) /\
                             (LEX:(term->term->bool)->(term)list->(term)list->bool)
                             ((<<):term->term->bool)
                             (targs:(term)list)
                             (sargs:(term)list))
                        ==> (!(si:term).
                                 (MEM:term->(term)list->bool) (si:term)
                                 (ss:(term)list)
                                 ==> (si:term) <<
                                     (Fn:num->(term)list->term) (f:num)
                                     (rs:(term)list)) [59]
                          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [term_DISTINCT; term_INJ; GSYM ALL_MEM]),37,36,57,58;
                        (Fn:num->(term)list->term) (g:num)
                        (ss:(term)list) <<
                        (Fn:num->(term)list->term) (f:num)
                        (rs:(term)list)
                        ==> (!(si:term).
                                 (MEM:term->(term)list->bool) (si:term)
                                 (ss:(term)list)
                                 ==> (si:term) <<
                                     (Fn:num->(term)list->term) (f:num)
                                     (rs:(term)list)) [60]
                          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [lpo_CASES]),37,36,57,59;
                        !(si:term).
                            (MEM:term->(term)list->bool) (si:term)
                            (ss:(term)list)
                            ==> (si:term) <<
                                (Fn:num->(term)list->term) (f:num)
                                (rs:(term)list) [61]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "Fn g ss << Fn f rs")),37,36,35,57,60;
                        (!(si:term).
                             (MEM:term->(term)list->bool) (si:term)
                             (ss:(term)list)
                             ==> (si:term) <<
                                 (Fn:num->(term)list->term) (f:num)
                                 (rs:(term)list))
                        ==> (Fn:num->(term)list->term) (h:num)
                            (ts:(term)list) <<
                            (Fn:num->(term)list->term) (f:num)
                            (rs:(term)list) [62]
                        proof
                          assume !(si:term).
                                     (MEM:term->(term)list->bool)
                                     (si:term)
                                     (ss:(term)list)
                                     ==> (si:term) <<
                                         (Fn:num->(term)list->term)
                                         (f:num)
                                         (rs:(term)list) [63];
                          (?(si:term).
                               (MEM:term->(term)list->bool) (si:term)
                               (ss:(term)list) /\
                               ((Fn:num->(term)list->term) (h:num)
                                (ts:(term)list) <<
                                (si:term) \/
                                (Fn:num->(term)list->term) (h:num)
                                (ts:(term)list) =
                                (si:term)))
                          ==> (Fn:num->(term)list->term) (h:num)
                              (ts:(term)list) <<
                              (Fn:num->(term)list->term) (f:num)
                              (rs:(term)list) [64]
                          proof
                            assume ?(si:term).
                                       (MEM:term->(term)list->bool)
                                       (si:term)
                                       (ss:(term)list) /\
                                       ((Fn:num->(term)list->term)
                                        (h:num)
                                        (ts:(term)list) <<
                                        (si:term) \/
                                        (Fn:num->(term)list->term)
                                        (h:num)
                                        (ts:(term)list) =
                                        (si:term)) [65];
                            !(si:term).
                                (Fn:num->(term)list->term) (h:num)
                                (ts:(term)list) <<
                                (si:term) \/
                                (Fn:num->(term)list->term) (h:num)
                                (ts:(term)list) =
                                (si:term)
                                ==> (MEM:term->(term)list->bool)
                                    (si:term)
                                    (ss:(term)list)
                                ==> (Fn:num->(term)list->term) (h:num)
                                    (ts:(term)list) <<
                                    (Fn:num->(term)list->term) (f:num)
                                    (rs:(term)list) [66]
                            proof
                              let si be term;
                              assume (Fn:num->(term)list->term) (h:num)
                                     (ts:(term)list) <<
                                     (si:term) \/
                                     (Fn:num->(term)list->term) (h:num)
                                     (ts:(term)list) =
                                     (si:term) [67];
                              assume (MEM:term->(term)list->bool)
                                     (si:term)
                                     (ss:(term)list) [68];
                              (Fn:num->(term)list->term) (h:num)
                              (ts:(term)list) <<
                              (si:term)
                              ==> (Fn:num->(term)list->term) (h:num)
                                  (ts:(term)list) <<
                                  (Fn:num->(term)list->term) (f:num)
                                  (rs:(term)list) [69]
                              proof
                                assume (Fn:num->(term)list->term)
                                       (h:num)
                                       (ts:(term)list) <<
                                       (si:term) [70];
                                (termsize:term->num) (si:term) <
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (g:num)
                                (ss:(term)list)) [71]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DESCENDANT_SMALLER),37,36,35,57,63,68,70,68;
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (f:num)
                                (rs:(term)list)) +
                                (termsize:term->num) (si:term) +
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (h:num)
                                (ts:(term)list)) <
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (f:num)
                                (rs:(term)list)) +
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (g:num)
                                (ss:(term)list)) +
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (h:num)
                                (ts:(term)list)) /\
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (f:num)
                                (rs:(term)list)) +
                                (termsize:term->num) (si:term) +
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (h:num)
                                (ts:(term)list)) =
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (f:num)
                                (rs:(term)list)) +
                                (termsize:term->num) (si:term) +
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (h:num)
                                (ts:(term)list)) /\
                                (Fn:num->(term)list->term) (h:num)
                                (ts:(term)list) <<
                                (si:term) /\
                                (si:term) <<
                                (Fn:num->(term)list->term) (f:num)
                                (rs:(term)list) [72]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [LT_ADD_LCANCEL; LT_ADD_RCANCEL]),37,36,35,57,63,68,70,71;
                                ?(s:term).
                                    (termsize:term->num)
                                    ((Fn:num->(term)list->term) (f:num)
                                    (rs:(term)list)) +
                                    (termsize:term->num) (si:term) +
                                    (termsize:term->num)
                                    ((Fn:num->(term)list->term) (h:num)
                                    (ts:(term)list)) <
                                    (termsize:term->num)
                                    ((Fn:num->(term)list->term) (f:num)
                                    (rs:(term)list)) +
                                    (termsize:term->num)
                                    ((Fn:num->(term)list->term) (g:num)
                                    (ss:(term)list)) +
                                    (termsize:term->num)
                                    ((Fn:num->(term)list->term) (h:num)
                                    (ts:(term)list)) /\
                                    (termsize:term->num)
                                    ((Fn:num->(term)list->term) (f:num)
                                    (rs:(term)list)) +
                                    (termsize:term->num) (s:term) +
                                    (termsize:term->num)
                                    ((Fn:num->(term)list->term) (h:num)
                                    (ts:(term)list)) =
                                    (termsize:term->num)
                                    ((Fn:num->(term)list->term) (f:num)
                                    (rs:(term)list)) +
                                    (termsize:term->num) (si:term) +
                                    (termsize:term->num)
                                    ((Fn:num->(term)list->term) (h:num)
                                    (ts:(term)list)) /\
                                    (Fn:num->(term)list->term) (h:num)
                                    (ts:(term)list) <<
                                    (s:term) /\
                                    (s:term) <<
                                    (Fn:num->(term)list->term) (f:num)
                                    (rs:(term)list) [73]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "si:term")),37,36,35,57,63,68,70,72;
                                (Fn:num->(term)list->term) (h:num)
                                (ts:(term)list) <<
                                (Fn:num->(term)list->term) (f:num)
                                (rs:(term)list) [74]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (fun th ->
     then_ (MATCH_MP_TAC th)
       (EXISTS_TAC
          (parse_term "termsize(Fn f rs) + termsize si + termsize (Fn h ts)")))),37,36,35,57,63,68,70,73;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),37,36,35,57,63,68,70,74;
                              (Fn:num->(term)list->term) (h:num)
                              (ts:(term)list) =
                              (si:term)
                              ==> (Fn:num->(term)list->term) (h:num)
                                  (ts:(term)list) <<
                                  (Fn:num->(term)list->term) (f:num)
                                  (rs:(term)list) [75]
                              proof
                                assume (Fn:num->(term)list->term)
                                       (h:num)
                                       (ts:(term)list) =
                                       (si:term) [76];
                              qed
                                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),37,36,35,57,63,68,76;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (FIRST_X_ASSUM DISJ_CASES_TAC),37,36,35,57,63,68,67,69,75;
                          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM
  (X_CHOOSE_THEN (parse_term "si:term")
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))),37,36,35,57,63,65,66;
                          ~(?(si:term).
                                (MEM:term->(term)list->bool) (si:term)
                                (ss:(term)list) /\
                                ((Fn:num->(term)list->term) (h:num)
                                 (ts:(term)list) <<
                                 (si:term) \/
                                 (Fn:num->(term)list->term) (h:num)
                                 (ts:(term)list) =
                                 (si:term)))
                          ==> (Fn:num->(term)list->term) (h:num)
                              (ts:(term)list) <<
                              (Fn:num->(term)list->term) (f:num)
                              (rs:(term)list) [77]
                          proof
                            assume ~(?(si:term).
                                         (MEM:term->(term)list->bool)
                                         (si:term)
                                         (ss:(term)list) /\
                                         ((Fn:num->(term)list->term)
                                          (h:num)
                                          (ts:(term)list) <<
                                          (si:term) \/
                                          (Fn:num->(term)list->term)
                                          (h:num)
                                          (ts:(term)list) =
                                          (si:term))) [78];
                            (?(fs:num) (sargs:(term)list) 
                                 (ft:num) (targs:(term)list) 
                                 (si:term).
                                 ((h:num) = (ft:num) /\
                                  (ts:(term)list) = (targs:(term)list)) /\
                                 ((g:num) = (fs:num) /\
                                  (ss:(term)list) = (sargs:(term)list)) /\
                                 (MEM:term->(term)list->bool) (si:term)
                                 (sargs:(term)list) /\
                                 ((Fn:num->(term)list->term) (ft:num)
                                  (targs:(term)list) <<
                                  (si:term) \/
                                  (si:term) =
                                  (Fn:num->(term)list->term) (ft:num)
                                  (targs:(term)list))) \/
                            (?(fs:num) (ft:num) (sargs:(term)list) 
                                 (targs:(term)list).
                                 ((h:num) = (ft:num) /\
                                  (ts:(term)list) = (targs:(term)list)) /\
                                 ((g:num) = (fs:num) /\
                                  (ss:(term)list) = (sargs:(term)list)) /\
                                 ((fs:num) > (ft:num) \/
                                  (fs:num) = (ft:num) /\
                                  (LENGTH:(term)list->num)
                                  (sargs:(term)list) >
                                  (LENGTH:(term)list->num)
                                  (targs:(term)list)) /\
                                 (!(x:term).
                                      (MEM:term->(term)list->bool)
                                      (x:term)
                                      (targs:(term)list)
                                      ==> (x:term) <<
                                          (Fn:num->(term)list->term)
                                          (fs:num)
                                          (sargs:(term)list))) \/
                            (?(f:num) (sargs:(term)list) 
                                 (targs:(term)list).
                                 ((h:num) = (f:num) /\
                                  (ts:(term)list) = (targs:(term)list)) /\
                                 ((g:num) = (f:num) /\
                                  (ss:(term)list) = (sargs:(term)list)) /\
                                 (!(x:term).
                                      (MEM:term->(term)list->bool)
                                      (x:term)
                                      (targs:(term)list)
                                      ==> (x:term) <<
                                          (Fn:num->(term)list->term)
                                          (f:num)
                                          (sargs:(term)list)) /\
                                 (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                 ((<<):term->term->bool)
                                 (targs:(term)list)
                                 (sargs:(term)list))
                            ==> (!(ti:term).
                                     (MEM:term->(term)list->bool)
                                     (ti:term)
                                     (ts:(term)list)
                                     ==> (ti:term) <<
                                         (Fn:num->(term)list->term)
                                         (g:num)
                                         (ss:(term)list)) [79]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC []),37,35,57,63,78;
                            (?(x:num).
                                 (Fn:num->(term)list->term) (h:num)
                                 (ts:(term)list) =
                                 (V:num->term) (x:num) /\
                                 (x:num) IN
                                 (FVT:term->num->bool)
                                 ((Fn:num->(term)list->term) (g:num)
                                 (ss:(term)list)) /\
                                 ~((Fn:num->(term)list->term) (g:num)
                                   (ss:(term)list) =
                                   (V:num->term) (x:num))) \/
                            (?(fs:num) (sargs:(term)list) 
                                 (ft:num) (targs:(term)list) 
                                 (si:term).
                                 (Fn:num->(term)list->term) (h:num)
                                 (ts:(term)list) =
                                 (Fn:num->(term)list->term) (ft:num)
                                 (targs:(term)list) /\
                                 (Fn:num->(term)list->term) (g:num)
                                 (ss:(term)list) =
                                 (Fn:num->(term)list->term) (fs:num)
                                 (sargs:(term)list) /\
                                 (MEM:term->(term)list->bool) (si:term)
                                 (sargs:(term)list) /\
                                 ((Fn:num->(term)list->term) (ft:num)
                                  (targs:(term)list) <<
                                  (si:term) \/
                                  (si:term) =
                                  (Fn:num->(term)list->term) (ft:num)
                                  (targs:(term)list))) \/
                            (?(fs:num) (ft:num) (sargs:(term)list) 
                                 (targs:(term)list).
                                 (Fn:num->(term)list->term) (h:num)
                                 (ts:(term)list) =
                                 (Fn:num->(term)list->term) (ft:num)
                                 (targs:(term)list) /\
                                 (Fn:num->(term)list->term) (g:num)
                                 (ss:(term)list) =
                                 (Fn:num->(term)list->term) (fs:num)
                                 (sargs:(term)list) /\
                                 ((fs:num) > (ft:num) \/
                                  (fs:num) = (ft:num) /\
                                  (LENGTH:(term)list->num)
                                  (sargs:(term)list) >
                                  (LENGTH:(term)list->num)
                                  (targs:(term)list)) /\
                                 (ALL:(term->bool)->(term)list->bool)
                                 (\(ti:term).
                                      (ti:term) <<
                                      (Fn:num->(term)list->term)
                                      (fs:num)
                                      (sargs:(term)list))
                                 (targs:(term)list)) \/
                            (?(f:num) (sargs:(term)list) 
                                 (targs:(term)list).
                                 (Fn:num->(term)list->term) (h:num)
                                 (ts:(term)list) =
                                 (Fn:num->(term)list->term) (f:num)
                                 (targs:(term)list) /\
                                 (Fn:num->(term)list->term) (g:num)
                                 (ss:(term)list) =
                                 (Fn:num->(term)list->term) (f:num)
                                 (sargs:(term)list) /\
                                 (ALL:(term->bool)->(term)list->bool)
                                 (\(ti:term).
                                      (ti:term) <<
                                      (Fn:num->(term)list->term)
                                      (f:num)
                                      (sargs:(term)list))
                                 (targs:(term)list) /\
                                 (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                 ((<<):term->term->bool)
                                 (targs:(term)list)
                                 (sargs:(term)list))
                            ==> (!(ti:term).
                                     (MEM:term->(term)list->bool)
                                     (ti:term)
                                     (ts:(term)list)
                                     ==> (ti:term) <<
                                         (Fn:num->(term)list->term)
                                         (g:num)
                                         (ss:(term)list)) [80]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [term_DISTINCT; term_INJ; GSYM ALL_MEM]),37,35,57,63,78,79;
                            (Fn:num->(term)list->term) (h:num)
                            (ts:(term)list) <<
                            (Fn:num->(term)list->term) (g:num)
                            (ss:(term)list)
                            ==> (!(ti:term).
                                     (MEM:term->(term)list->bool)
                                     (ti:term)
                                     (ts:(term)list)
                                     ==> (ti:term) <<
                                         (Fn:num->(term)list->term)
                                         (g:num)
                                         (ss:(term)list)) [81]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [lpo_CASES]),37,35,57,63,78,80;
                            !(ti:term).
                                (MEM:term->(term)list->bool) (ti:term)
                                (ts:(term)list)
                                ==> (ti:term) <<
                                    (Fn:num->(term)list->term) (g:num)
                                    (ss:(term)list) [82]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "Fn h ts << Fn g ss")),37,36,35,57,63,78,81;
                            (!(ti:term).
                                 (MEM:term->(term)list->bool) (ti:term)
                                 (ts:(term)list)
                                 ==> (ti:term) <<
                                     (Fn:num->(term)list->term) (g:num)
                                     (ss:(term)list))
                            ==> (Fn:num->(term)list->term) (h:num)
                                (ts:(term)list) <<
                                (Fn:num->(term)list->term) (f:num)
                                (rs:(term)list) [83]
                            proof
                              assume !(ti:term).
                                         (MEM:term->(term)list->bool)
                                         (ti:term)
                                         (ts:(term)list)
                                         ==> (ti:term) <<
                                             (Fn:num->(term)list->term)
                                             (g:num)
                                             (ss:(term)list) [84];
                              !(ti:term).
                                  (MEM:term->(term)list->bool)
                                  (ti:term)
                                  (ts:(term)list)
                                  ==> (ti:term) <<
                                      (Fn:num->(term)list->term)
                                      (f:num)
                                      (rs:(term)list) [85]
                              proof
                                let ti be term;
                                assume (MEM:term->(term)list->bool)
                                       (ti:term)
                                       (ts:(term)list) [86];
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (f:num)
                                (rs:(term)list)) +
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (g:num)
                                (ss:(term)list)) +
                                (termsize:term->num) (ti:term) <
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (f:num)
                                (rs:(term)list)) +
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (g:num)
                                (ss:(term)list)) +
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (h:num)
                                (ts:(term)list)) /\
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (f:num)
                                (rs:(term)list)) +
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (g:num)
                                (ss:(term)list)) +
                                (termsize:term->num) (ti:term) =
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (f:num)
                                (rs:(term)list)) +
                                (termsize:term->num)
                                ((Fn:num->(term)list->term) (g:num)
                                (ss:(term)list)) +
                                (termsize:term->num) (ti:term) /\
                                (ti:term) <<
                                (Fn:num->(term)list->term) (g:num)
                                (ss:(term)list) /\
                                (Fn:num->(term)list->term) (g:num)
                                (ss:(term)list) <<
                                (Fn:num->(term)list->term) (f:num)
                                (rs:(term)list) [87]
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [LT_ADD_LCANCEL; DESCENDANT_SMALLER]),37,36,35,57,63,78,84,86;
                                ?(s:term).
                                    (termsize:term->num)
                                    ((Fn:num->(term)list->term) (f:num)
                                    (rs:(term)list)) +
                                    (termsize:term->num)
                                    ((Fn:num->(term)list->term) (g:num)
                                    (ss:(term)list)) +
                                    (termsize:term->num) (ti:term) <
                                    (termsize:term->num)
                                    ((Fn:num->(term)list->term) (f:num)
                                    (rs:(term)list)) +
                                    (termsize:term->num)
                                    ((Fn:num->(term)list->term) (g:num)
                                    (ss:(term)list)) +
                                    (termsize:term->num)
                                    ((Fn:num->(term)list->term) (h:num)
                                    (ts:(term)list)) /\
                                    (termsize:term->num)
                                    ((Fn:num->(term)list->term) (f:num)
                                    (rs:(term)list)) +
                                    (termsize:term->num) (s:term) +
                                    (termsize:term->num) (ti:term) =
                                    (termsize:term->num)
                                    ((Fn:num->(term)list->term) (f:num)
                                    (rs:(term)list)) +
                                    (termsize:term->num)
                                    ((Fn:num->(term)list->term) (g:num)
                                    (ss:(term)list)) +
                                    (termsize:term->num) (ti:term) /\
                                    (ti:term) << (s:term) /\
                                    (s:term) <<
                                    (Fn:num->(term)list->term) (f:num)
                                    (rs:(term)list) [88]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "Fn g ss")),37,36,35,57,63,78,84,86,87;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (fun th ->
     then_ (MATCH_MP_TAC th)
       (EXISTS_TAC
          (parse_term "termsize (Fn f rs) + termsize (Fn g ss) + termsize ti")))),37,36,35,57,63,78,84,86,88;
                              (!(ti:term).
                                   (MEM:term->(term)list->bool)
                                   (ti:term)
                                   (ts:(term)list)
                                   ==> (ti:term) <<
                                       (Fn:num->(term)list->term)
                                       (f:num)
                                       (rs:(term)list))
                              ==> (Fn:num->(term)list->term) (h:num)
                                  (ts:(term)list) <<
                                  (Fn:num->(term)list->term) (f:num)
                                  (rs:(term)list) [89]
                              proof
                                assume !(ti:term).
                                           (MEM:term->(term)list->bool)
                                           (ti:term)
                                           (ts:(term)list)
                                           ==> (ti:term) <<
                                               (Fn:num->(term)list->term)
                                               (f:num)
                                               (rs:(term)list) [90];
                                (g:num) < (f:num) \/
                                (g:num) = (f:num) /\
                                (LENGTH:(term)list->num)
                                (ss:(term)list) <
                                (LENGTH:(term)list->num)
                                (rs:(term)list)
                                ==> ((h:num) < (g:num) \/
                                     (h:num) = (g:num) /\
                                     (LENGTH:(term)list->num)
                                     (ts:(term)list) <
                                     (LENGTH:(term)list->num)
                                     (ss:(term)list)) \/
                                    (h:num) = (g:num) /\
                                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                    ((<<):term->term->bool)
                                    (ts:(term)list)
                                    (ss:(term)list)
                                ==> (?(gi:term).
                                         (MEM:term->(term)list->bool)
                                         (gi:term)
                                         (rs:(term)list) /\
                                         ((Fn:num->(term)list->term)
                                          (h:num)
                                          (ts:(term)list) <<
                                          (gi:term) \/
                                          (Fn:num->(term)list->term)
                                          (h:num)
                                          (ts:(term)list) =
                                          (gi:term))) \/
                                    ((h:num) < (f:num) \/
                                     (h:num) = (f:num) /\
                                     (LENGTH:(term)list->num)
                                     (ts:(term)list) <
                                     (LENGTH:(term)list->num)
                                     (rs:(term)list)) \/
                                    (h:num) = (f:num) /\
                                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                    ((<<):term->term->bool)
                                    (ts:(term)list)
                                    (rs:(term)list) [91]
                                proof
                                  assume (g:num) < (f:num) \/
                                         (g:num) = (f:num) /\
                                         (LENGTH:(term)list->num)
                                         (ss:(term)list) <
                                         (LENGTH:(term)list->num)
                                         (rs:(term)list) [92];
                                qed
                                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LT_TRANS; LEX_LENGTH]),37,57,63,78,84,90,92;
                                (g:num) = (f:num) /\
                                (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                ((<<):term->term->bool)
                                (ss:(term)list)
                                (rs:(term)list)
                                ==> ((h:num) < (g:num) \/
                                     (h:num) = (g:num) /\
                                     (LENGTH:(term)list->num)
                                     (ts:(term)list) <
                                     (LENGTH:(term)list->num)
                                     (ss:(term)list)) \/
                                    (h:num) = (g:num) /\
                                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                    ((<<):term->term->bool)
                                    (ts:(term)list)
                                    (ss:(term)list)
                                ==> (?(gi:term).
                                         (MEM:term->(term)list->bool)
                                         (gi:term)
                                         (rs:(term)list) /\
                                         ((Fn:num->(term)list->term)
                                          (h:num)
                                          (ts:(term)list) <<
                                          (gi:term) \/
                                          (Fn:num->(term)list->term)
                                          (h:num)
                                          (ts:(term)list) =
                                          (gi:term))) \/
                                    ((h:num) < (f:num) \/
                                     (h:num) = (f:num) /\
                                     (LENGTH:(term)list->num)
                                     (ts:(term)list) <
                                     (LENGTH:(term)list->num)
                                     (rs:(term)list)) \/
                                    (h:num) = (f:num) /\
                                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                    ((<<):term->term->bool)
                                    (ts:(term)list)
                                    (rs:(term)list) [93]
                                proof
                                  assume (g:num) = (f:num) /\
                                         (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                         ((<<):term->term->bool)
                                         (ss:(term)list)
                                         (rs:(term)list) [94];
                                  (h:num) < (g:num) \/
                                  (h:num) = (g:num) /\
                                  (LENGTH:(term)list->num)
                                  (ts:(term)list) <
                                  (LENGTH:(term)list->num)
                                  (ss:(term)list)
                                  ==> (?(gi:term).
                                           (MEM:term->(term)list->bool)
                                           (gi:term)
                                           (rs:(term)list) /\
                                           ((Fn:num->(term)list->term)
                                            (h:num)
                                            (ts:(term)list) <<
                                            (gi:term) \/
                                            (Fn:num->(term)list->term)
                                            (h:num)
                                            (ts:(term)list) =
                                            (gi:term))) \/
                                      ((h:num) < (f:num) \/
                                       (h:num) = (f:num) /\
                                       (LENGTH:(term)list->num)
                                       (ts:(term)list) <
                                       (LENGTH:(term)list->num)
                                       (rs:(term)list)) \/
                                      (h:num) = (f:num) /\
                                      (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                      ((<<):term->term->bool)
                                      (ts:(term)list)
                                      (rs:(term)list) [95]
                                  proof
                                    assume (h:num) < (g:num) \/
                                           (h:num) = (g:num) /\
                                           (LENGTH:(term)list->num)
                                           (ts:(term)list) <
                                           (LENGTH:(term)list->num)
                                           (ss:(term)list) [96];
                                  qed
                                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LT_TRANS; LEX_LENGTH]),37,57,63,78,84,90,94,96;
                                  (h:num) = (g:num) /\
                                  (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                  ((<<):term->term->bool)
                                  (ts:(term)list)
                                  (ss:(term)list)
                                  ==> (?(gi:term).
                                           (MEM:term->(term)list->bool)
                                           (gi:term)
                                           (rs:(term)list) /\
                                           ((Fn:num->(term)list->term)
                                            (h:num)
                                            (ts:(term)list) <<
                                            (gi:term) \/
                                            (Fn:num->(term)list->term)
                                            (h:num)
                                            (ts:(term)list) =
                                            (gi:term))) \/
                                      ((h:num) < (f:num) \/
                                       (h:num) = (f:num) /\
                                       (LENGTH:(term)list->num)
                                       (ts:(term)list) <
                                       (LENGTH:(term)list->num)
                                       (rs:(term)list)) \/
                                      (h:num) = (f:num) /\
                                      (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                      ((<<):term->term->bool)
                                      (ts:(term)list)
                                      (rs:(term)list) [97]
                                  proof
                                    assume (h:num) = (g:num) /\
                                           (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                           ((<<):term->term->bool)
                                           (ts:(term)list)
                                           (ss:(term)list) [98];
                                    !(b:term) (c:term) (a:term).
                                        (MEM:term->(term)list->bool)
                                        (a:term)
                                        (rs:(term)list) /\
                                        (MEM:term->(term)list->bool)
                                        (b:term)
                                        (ss:(term)list) /\
                                        (MEM:term->(term)list->bool)
                                        (c:term)
                                        (ts:(term)list) /\
                                        (c:term) << (b:term) /\
                                        (b:term) << (a:term)
                                        ==> (c:term) << (a:term) [99]
                                    proof
                                      let b c a be term;
                                      (b:term) << (a:term)
                                      ==> (c:term) << (b:term)
                                      ==> (MEM:term->(term)list->bool)
                                          (c:term)
                                          (ts:(term)list)
                                      ==> (MEM:term->(term)list->bool)
                                          (b:term)
                                          (ss:(term)list)
                                      ==> (MEM:term->(term)list->bool)
                                          (a:term)
                                          (rs:(term)list)
                                      ==> (c:term) << (a:term) [100]
                                      proof
                                        assume (b:term) << (a:term) [101];
                                        assume (c:term) << (b:term) [102];
                                        assume (MEM:term->(term)list->bool)
                                               (c:term)
                                               (ts:(term)list) [103];
                                        assume (MEM:term->(term)list->bool)
                                               (b:term)
                                               (ss:(term)list) [104];
                                        assume (MEM:term->(term)list->bool)
                                               (a:term)
                                               (rs:(term)list) [105];
                                        (termsize:term->num) (a:term) <
                                        (termsize:term->num)
                                        ((Fn:num->(term)list->term)
                                         (f:num)
                                        (rs:(term)list)) [106]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DESCENDANT_SMALLER]),37,57,63,78,84,90,105,104,103,102,101;
                                        (termsize:term->num) (b:term) <
                                        (termsize:term->num)
                                        ((Fn:num->(term)list->term)
                                         (g:num)
                                        (ss:(term)list)) [107]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DESCENDANT_SMALLER]),37,57,63,78,84,90,105,104,103,102,101;
                                        (termsize:term->num) (c:term) <
                                        (termsize:term->num)
                                        ((Fn:num->(term)list->term)
                                         (h:num)
                                        (ts:(term)list)) [108]
                                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [DESCENDANT_SMALLER]),37,57,63,78,84,90,105,104,103,102,101;
                                        (termsize:term->num) (a:term) +
                                        (termsize:term->num) (b:term) +
                                        (termsize:term->num) (c:term) <
                                        (termsize:term->num)
                                        ((Fn:num->(term)list->term)
                                         (f:num)
                                        (rs:(term)list)) +
                                        (termsize:term->num)
                                        ((Fn:num->(term)list->term)
                                         (g:num)
                                        (ss:(term)list)) +
                                        (termsize:term->num)
                                        ((Fn:num->(term)list->term)
                                         (h:num)
                                        (ts:(term)list)) [109]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT (then_ (MATCH_MP_TAC LT_ADD2) CONJ_TAC)),37,57,63,78,84,90,105,104,103,102,101,106,107,108;
                                        (termsize:term->num) (a:term) +
                                        (termsize:term->num) (b:term) +
                                        (termsize:term->num) (c:term) <
                                        (termsize:term->num)
                                        ((Fn:num->(term)list->term)
                                         (f:num)
                                        (rs:(term)list)) +
                                        (termsize:term->num)
                                        ((Fn:num->(term)list->term)
                                         (g:num)
                                        (ss:(term)list)) +
                                        (termsize:term->num)
                                        ((Fn:num->(term)list->term)
                                         (h:num)
                                        (ts:(term)list)) /\
                                        (termsize:term->num) (a:term) +
                                        (termsize:term->num) (b:term) +
                                        (termsize:term->num) (c:term) =
                                        (termsize:term->num) (a:term) +
                                        (termsize:term->num) (b:term) +
                                        (termsize:term->num) (c:term) /\
                                        (c:term) << (b:term) /\
                                        (b:term) << (a:term) [110]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),37,57,63,78,84,90,105,104,103,102,101,109;
                                        ?(s:term).
                                            (termsize:term->num)
                                            (a:term) +
                                            (termsize:term->num)
                                            (b:term) +
                                            (termsize:term->num)
                                            (c:term) <
                                            (termsize:term->num)
                                            ((Fn:num->(term)list->term)
                                             (f:num)
                                            (rs:(term)list)) +
                                            (termsize:term->num)
                                            ((Fn:num->(term)list->term)
                                             (g:num)
                                            (ss:(term)list)) +
                                            (termsize:term->num)
                                            ((Fn:num->(term)list->term)
                                             (h:num)
                                            (ts:(term)list)) /\
                                            (termsize:term->num)
                                            (a:term) +
                                            (termsize:term->num)
                                            (s:term) +
                                            (termsize:term->num)
                                            (c:term) =
                                            (termsize:term->num)
                                            (a:term) +
                                            (termsize:term->num)
                                            (b:term) +
                                            (termsize:term->num)
                                            (c:term) /\
                                            (c:term) << (s:term) /\
                                            (s:term) << (a:term) [111]
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "b:term")),37,57,63,78,84,90,105,104,103,102,101,110;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (fun th ->
     then_ (MATCH_MP_TAC th)
       (EXISTS_TAC (parse_term "termsize a + termsize b + termsize c")))),37,57,63,78,84,90,105,104,103,102,101,111;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),37,57,63,78,84,90,100;
                                    !(r:term) (s:term) (t:term).
                                        (MEM:term->(term)list->bool)
                                        (r:term)
                                        (rs:(term)list) /\
                                        (MEM:term->(term)list->bool)
                                        (s:term)
                                        (ss:(term)list) /\
                                        (MEM:term->(term)list->bool)
                                        (t:term)
                                        (ts:(term)list) /\
                                        (t:term) << (s:term) /\
                                        (s:term) << (r:term)
                                        ==> (t:term) << (r:term) [112]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC
  [parse_term "a:term"; parse_term "b:term"; parse_term "c:term"]),37,57,63,78,84,90,99;
                                    (!(r:term) (s:term) (t:term).
                                         (MEM:term->(term)list->bool)
                                         (r:term)
                                         [] /\
                                         (MEM:term->(term)list->bool)
                                         (s:term)
                                         [] /\
                                         (MEM:term->(term)list->bool)
                                         (t:term)
                                         [] /\
                                         (t:term) << (s:term) /\
                                         (s:term) << (r:term)
                                         ==> (t:term) << (r:term))
                                    ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                        ((<<):term->term->bool)
                                        []
                                        []
                                    ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                        ((<<):term->term->bool)
                                        []
                                        []
                                    ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                        ((<<):term->term->bool)
                                        []
                                        [] [113]
                                      from REWRITE_TAC [LEX; MEM];
                                    !(h:term) (t:(term)list).
                                        ((!(r:term) (s:term) 
                                              (t':term).
                                              (MEM:term->(term)list->bool)
                                              (r:term)
                                              (t:(term)list) /\
                                              (MEM:term->(term)list->bool)
                                              (s:term)
                                              [] /\
                                              (MEM:term->(term)list->bool)
                                              (t':term)
                                              [] /\
                                              (t':term) << (s:term) /\
                                              (s:term) << (r:term)
                                              ==> (t':term) << (r:term))
                                         ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                             ((<<):term->term->bool)
                                             []
                                             (t:(term)list)
                                         ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                             ((<<):term->term->bool)
                                             []
                                             []
                                         ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                             ((<<):term->term->bool)
                                             []
                                             (t:(term)list))
                                        ==> (!(r:term) (s:term) 
                                                 (t':term).
                                                 (MEM:term->(term)list->bool)
                                                 (r:term)
                                                 ((CONS:term->(term)list->(term)list)
                                                  (h:term)
                                                 (t:(term)list)) /\
                                                 (MEM:term->(term)list->bool)
                                                 (s:term)
                                                 [] /\
                                                 (MEM:term->(term)list->bool)
                                                 (t':term)
                                                 [] /\
                                                 (t':term) << (s:term) /\
                                                 (s:term) << (r:term)
                                                 ==> (t':term) <<
                                                     (r:term))
                                        ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            []
                                            ((CONS:term->(term)list->(term)list)
                                             (h:term)
                                            (t:(term)list))
                                        ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            []
                                            []
                                        ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            []
                                            ((CONS:term->(term)list->(term)list)
                                             (h:term)
                                            (t:(term)list)) [114]
                                    proof
                                      let h be term;
                                      let t be (term)list;
                                      assume (!(r:term) (s:term) (t':term).
                                                  (MEM:term->(term)list->bool)
                                                  (r:term)
                                                  (t:(term)list) /\
                                                  (MEM:term->(term)list->bool)
                                                  (s:term)
                                                  [] /\
                                                  (MEM:term->(term)list->bool)
                                                  (t':term)
                                                  [] /\
                                                  (t':term) << (s:term) /\
                                                  (s:term) << (r:term)
                                                  ==> (t':term) <<
                                                      (r:term))
                                             ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                 ((<<):term->term->bool)
                                                 []
                                                 (t:(term)list)
                                             ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                 ((<<):term->term->bool)
                                                 []
                                                 []
                                             ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                 ((<<):term->term->bool)
                                                 []
                                                 (t:(term)list) [115];
                                    qed
                                      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LEX; MEM]),115;
                                    !(h:term) (t:(term)list).
                                        (!(rs:(term)list).
                                             (!(r:term) (s:term) 
                                                  (t':term).
                                                  (MEM:term->(term)list->bool)
                                                  (r:term)
                                                  (rs:(term)list) /\
                                                  (MEM:term->(term)list->bool)
                                                  (s:term)
                                                  (t:(term)list) /\
                                                  (MEM:term->(term)list->bool)
                                                  (t':term)
                                                  [] /\
                                                  (t':term) << (s:term) /\
                                                  (s:term) << (r:term)
                                                  ==> (t':term) <<
                                                      (r:term))
                                             ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                 ((<<):term->term->bool)
                                                 (t:(term)list)
                                                 (rs:(term)list)
                                             ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                 ((<<):term->term->bool)
                                                 []
                                                 (t:(term)list)
                                             ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                 ((<<):term->term->bool)
                                                 []
                                                 (rs:(term)list))
                                        ==> (!(r:term) (s:term) 
                                                 (t':term).
                                                 (MEM:term->(term)list->bool)
                                                 (r:term)
                                                 [] /\
                                                 (MEM:term->(term)list->bool)
                                                 (s:term)
                                                 ((CONS:term->(term)list->(term)list)
                                                  (h:term)
                                                 (t:(term)list)) /\
                                                 (MEM:term->(term)list->bool)
                                                 (t':term)
                                                 [] /\
                                                 (t':term) << (s:term) /\
                                                 (s:term) << (r:term)
                                                 ==> (t':term) <<
                                                     (r:term))
                                        ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            ((CONS:term->(term)list->(term)list)
                                             (h:term)
                                            (t:(term)list))
                                            []
                                        ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            []
                                            ((CONS:term->(term)list->(term)list)
                                             (h:term)
                                            (t:(term)list))
                                        ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            []
                                            [] [116]
                                    proof
                                      let h be term;
                                      let t be (term)list;
                                      assume !(rs:(term)list).
                                                 (!(r:term) (s:term) (t':term).
                                                      (MEM:term->(term)list->bool)
                                                      (r:term)
                                                      (rs:(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (s:term)
                                                      (t:(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (t':term)
                                                      [] /\
                                                      (t':term) <<
                                                      (s:term) /\
                                                      (s:term) <<
                                                      (r:term)
                                                      ==> (t':term) <<
                                                          (r:term))
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (t:(term)list)
                                                     (rs:(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     []
                                                     (t:(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     []
                                                     (rs:(term)list) [117];
                                    qed
                                      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LEX; MEM]),117;
                                    !(h:term) (h':term) (t:(term)list) 
                                        (t':(term)list).
                                        ((!(r:term) (s:term) 
                                              (t'':term).
                                              (MEM:term->(term)list->bool)
                                              (r:term)
                                              (t':(term)list) /\
                                              (MEM:term->(term)list->bool)
                                              (s:term)
                                              ((CONS:term->(term)list->(term)list)
                                               (h:term)
                                              (t:(term)list)) /\
                                              (MEM:term->(term)list->bool)
                                              (t'':term)
                                              [] /\
                                              (t'':term) << (s:term) /\
                                              (s:term) << (r:term)
                                              ==> (t'':term) <<
                                                  (r:term))
                                         ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                             ((<<):term->term->bool)
                                             ((CONS:term->(term)list->(term)list)
                                              (h:term)
                                             (t:(term)list))
                                             (t':(term)list)
                                         ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                             ((<<):term->term->bool)
                                             []
                                             ((CONS:term->(term)list->(term)list)
                                              (h:term)
                                             (t:(term)list))
                                         ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                             ((<<):term->term->bool)
                                             []
                                             (t':(term)list))
                                        ==> (!(rs:(term)list).
                                                 (!(r:term) 
                                                      (s:term) 
                                                      (t':term).
                                                      (MEM:term->(term)list->bool)
                                                      (r:term)
                                                      (rs:(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (s:term)
                                                      (t:(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (t':term)
                                                      [] /\
                                                      (t':term) <<
                                                      (s:term) /\
                                                      (s:term) <<
                                                      (r:term)
                                                      ==> (t':term) <<
                                                          (r:term))
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (t:(term)list)
                                                     (rs:(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     []
                                                     (t:(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     []
                                                     (rs:(term)list))
                                        ==> (!(r:term) (s:term) 
                                                 (t'':term).
                                                 (MEM:term->(term)list->bool)
                                                 (r:term)
                                                 ((CONS:term->(term)list->(term)list)
                                                  (h':term)
                                                 (t':(term)list)) /\
                                                 (MEM:term->(term)list->bool)
                                                 (s:term)
                                                 ((CONS:term->(term)list->(term)list)
                                                  (h:term)
                                                 (t:(term)list)) /\
                                                 (MEM:term->(term)list->bool)
                                                 (t'':term)
                                                 [] /\
                                                 (t'':term) << (s:term) /\
                                                 (s:term) << (r:term)
                                                 ==> (t'':term) <<
                                                     (r:term))
                                        ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            ((CONS:term->(term)list->(term)list)
                                             (h:term)
                                            (t:(term)list))
                                            ((CONS:term->(term)list->(term)list)
                                             (h':term)
                                            (t':(term)list))
                                        ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            []
                                            ((CONS:term->(term)list->(term)list)
                                             (h:term)
                                            (t:(term)list))
                                        ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            []
                                            ((CONS:term->(term)list->(term)list)
                                             (h':term)
                                            (t':(term)list)) [118]
                                    proof
                                      let h h' be term;
                                      let t t' be (term)list;
                                      assume (!(r:term) (s:term) (t'':term).
                                                  (MEM:term->(term)list->bool)
                                                  (r:term)
                                                  (t':(term)list) /\
                                                  (MEM:term->(term)list->bool)
                                                  (s:term)
                                                  ((CONS:term->(term)list->(term)list)
                                                   (h:term)
                                                  (t:(term)list)) /\
                                                  (MEM:term->(term)list->bool)
                                                  (t'':term)
                                                  [] /\
                                                  (t'':term) <<
                                                  (s:term) /\
                                                  (s:term) << (r:term)
                                                  ==> (t'':term) <<
                                                      (r:term))
                                             ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                 ((<<):term->term->bool)
                                                 ((CONS:term->(term)list->(term)list)
                                                  (h:term)
                                                 (t:(term)list))
                                                 (t':(term)list)
                                             ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                 ((<<):term->term->bool)
                                                 []
                                                 ((CONS:term->(term)list->(term)list)
                                                  (h:term)
                                                 (t:(term)list))
                                             ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                 ((<<):term->term->bool)
                                                 []
                                                 (t':(term)list) [119];
                                      assume !(rs:(term)list).
                                                 (!(r:term) (s:term) (t':term).
                                                      (MEM:term->(term)list->bool)
                                                      (r:term)
                                                      (rs:(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (s:term)
                                                      (t:(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (t':term)
                                                      [] /\
                                                      (t':term) <<
                                                      (s:term) /\
                                                      (s:term) <<
                                                      (r:term)
                                                      ==> (t':term) <<
                                                          (r:term))
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (t:(term)list)
                                                     (rs:(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     []
                                                     (t:(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     []
                                                     (rs:(term)list) [120];
                                    qed
                                      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LEX; MEM]),120,119;
                                    !(h:term) (t:(term)list).
                                        (!(ss:(term)list) (rs:(term)list).
                                             (!(r:term) (s:term) 
                                                  (t':term).
                                                  (MEM:term->(term)list->bool)
                                                  (r:term)
                                                  (rs:(term)list) /\
                                                  (MEM:term->(term)list->bool)
                                                  (s:term)
                                                  (ss:(term)list) /\
                                                  (MEM:term->(term)list->bool)
                                                  (t':term)
                                                  (t:(term)list) /\
                                                  (t':term) << (s:term) /\
                                                  (s:term) << (r:term)
                                                  ==> (t':term) <<
                                                      (r:term))
                                             ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                 ((<<):term->term->bool)
                                                 (ss:(term)list)
                                                 (rs:(term)list)
                                             ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                 ((<<):term->term->bool)
                                                 (t:(term)list)
                                                 (ss:(term)list)
                                             ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                 ((<<):term->term->bool)
                                                 (t:(term)list)
                                                 (rs:(term)list))
                                        ==> (!(r:term) (s:term) 
                                                 (t':term).
                                                 (MEM:term->(term)list->bool)
                                                 (r:term)
                                                 [] /\
                                                 (MEM:term->(term)list->bool)
                                                 (s:term)
                                                 [] /\
                                                 (MEM:term->(term)list->bool)
                                                 (t':term)
                                                 ((CONS:term->(term)list->(term)list)
                                                  (h:term)
                                                 (t:(term)list)) /\
                                                 (t':term) << (s:term) /\
                                                 (s:term) << (r:term)
                                                 ==> (t':term) <<
                                                     (r:term))
                                        ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            []
                                            []
                                        ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            ((CONS:term->(term)list->(term)list)
                                             (h:term)
                                            (t:(term)list))
                                            []
                                        ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            ((CONS:term->(term)list->(term)list)
                                             (h:term)
                                            (t:(term)list))
                                            [] [121]
                                    proof
                                      let h be term;
                                      let t be (term)list;
                                      assume !(ss:(term)list) (rs:(term)list).
                                                 (!(r:term) (s:term) (t':term).
                                                      (MEM:term->(term)list->bool)
                                                      (r:term)
                                                      (rs:(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (s:term)
                                                      (ss:(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (t':term)
                                                      (t:(term)list) /\
                                                      (t':term) <<
                                                      (s:term) /\
                                                      (s:term) <<
                                                      (r:term)
                                                      ==> (t':term) <<
                                                          (r:term))
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (ss:(term)list)
                                                     (rs:(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (t:(term)list)
                                                     (ss:(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (t:(term)list)
                                                     (rs:(term)list) [122];
                                    qed
                                      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LEX; MEM]),122;
                                    !(h:term) (h':term) (t:(term)list) 
                                        (t':(term)list).
                                        ((!(r:term) (s:term) 
                                              (t'':term).
                                              (MEM:term->(term)list->bool)
                                              (r:term)
                                              (t':(term)list) /\
                                              (MEM:term->(term)list->bool)
                                              (s:term)
                                              [] /\
                                              (MEM:term->(term)list->bool)
                                              (t'':term)
                                              ((CONS:term->(term)list->(term)list)
                                               (h:term)
                                              (t:(term)list)) /\
                                              (t'':term) << (s:term) /\
                                              (s:term) << (r:term)
                                              ==> (t'':term) <<
                                                  (r:term))
                                         ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                             ((<<):term->term->bool)
                                             []
                                             (t':(term)list)
                                         ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                             ((<<):term->term->bool)
                                             ((CONS:term->(term)list->(term)list)
                                              (h:term)
                                             (t:(term)list))
                                             []
                                         ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                             ((<<):term->term->bool)
                                             ((CONS:term->(term)list->(term)list)
                                              (h:term)
                                             (t:(term)list))
                                             (t':(term)list))
                                        ==> (!(ss:(term)list) 
                                                 (rs:(term)list).
                                                 (!(r:term) 
                                                      (s:term) 
                                                      (t':term).
                                                      (MEM:term->(term)list->bool)
                                                      (r:term)
                                                      (rs:(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (s:term)
                                                      (ss:(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (t':term)
                                                      (t:(term)list) /\
                                                      (t':term) <<
                                                      (s:term) /\
                                                      (s:term) <<
                                                      (r:term)
                                                      ==> (t':term) <<
                                                          (r:term))
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (ss:(term)list)
                                                     (rs:(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (t:(term)list)
                                                     (ss:(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (t:(term)list)
                                                     (rs:(term)list))
                                        ==> (!(r:term) (s:term) 
                                                 (t'':term).
                                                 (MEM:term->(term)list->bool)
                                                 (r:term)
                                                 ((CONS:term->(term)list->(term)list)
                                                  (h':term)
                                                 (t':(term)list)) /\
                                                 (MEM:term->(term)list->bool)
                                                 (s:term)
                                                 [] /\
                                                 (MEM:term->(term)list->bool)
                                                 (t'':term)
                                                 ((CONS:term->(term)list->(term)list)
                                                  (h:term)
                                                 (t:(term)list)) /\
                                                 (t'':term) << (s:term) /\
                                                 (s:term) << (r:term)
                                                 ==> (t'':term) <<
                                                     (r:term))
                                        ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            []
                                            ((CONS:term->(term)list->(term)list)
                                             (h':term)
                                            (t':(term)list))
                                        ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            ((CONS:term->(term)list->(term)list)
                                             (h:term)
                                            (t:(term)list))
                                            []
                                        ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            ((CONS:term->(term)list->(term)list)
                                             (h:term)
                                            (t:(term)list))
                                            ((CONS:term->(term)list->(term)list)
                                             (h':term)
                                            (t':(term)list)) [123]
                                    proof
                                      let h h' be term;
                                      let t t' be (term)list;
                                      assume (!(r:term) (s:term) (t'':term).
                                                  (MEM:term->(term)list->bool)
                                                  (r:term)
                                                  (t':(term)list) /\
                                                  (MEM:term->(term)list->bool)
                                                  (s:term)
                                                  [] /\
                                                  (MEM:term->(term)list->bool)
                                                  (t'':term)
                                                  ((CONS:term->(term)list->(term)list)
                                                   (h:term)
                                                  (t:(term)list)) /\
                                                  (t'':term) <<
                                                  (s:term) /\
                                                  (s:term) << (r:term)
                                                  ==> (t'':term) <<
                                                      (r:term))
                                             ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                 ((<<):term->term->bool)
                                                 []
                                                 (t':(term)list)
                                             ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                 ((<<):term->term->bool)
                                                 ((CONS:term->(term)list->(term)list)
                                                  (h:term)
                                                 (t:(term)list))
                                                 []
                                             ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                 ((<<):term->term->bool)
                                                 ((CONS:term->(term)list->(term)list)
                                                  (h:term)
                                                 (t:(term)list))
                                                 (t':(term)list) [124];
                                      assume !(ss:(term)list) (rs:(term)list).
                                                 (!(r:term) (s:term) (t':term).
                                                      (MEM:term->(term)list->bool)
                                                      (r:term)
                                                      (rs:(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (s:term)
                                                      (ss:(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (t':term)
                                                      (t:(term)list) /\
                                                      (t':term) <<
                                                      (s:term) /\
                                                      (s:term) <<
                                                      (r:term)
                                                      ==> (t':term) <<
                                                          (r:term))
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (ss:(term)list)
                                                     (rs:(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (t:(term)list)
                                                     (ss:(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (t:(term)list)
                                                     (rs:(term)list) [125];
                                    qed
                                      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LEX; MEM]),125,124;
                                    !(h':term) (h:term) (t':(term)list) 
                                        (t:(term)list).
                                        (!(rs:(term)list).
                                             (!(r:term) (s:term) 
                                                  (t'':term).
                                                  (MEM:term->(term)list->bool)
                                                  (r:term)
                                                  (rs:(term)list) /\
                                                  (MEM:term->(term)list->bool)
                                                  (s:term)
                                                  (t':(term)list) /\
                                                  (MEM:term->(term)list->bool)
                                                  (t'':term)
                                                  ((CONS:term->(term)list->(term)list)
                                                   (h:term)
                                                  (t:(term)list)) /\
                                                  (t'':term) <<
                                                  (s:term) /\
                                                  (s:term) << (r:term)
                                                  ==> (t'':term) <<
                                                      (r:term))
                                             ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                 ((<<):term->term->bool)
                                                 (t':(term)list)
                                                 (rs:(term)list)
                                             ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                 ((<<):term->term->bool)
                                                 ((CONS:term->(term)list->(term)list)
                                                  (h:term)
                                                 (t:(term)list))
                                                 (t':(term)list)
                                             ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                 ((<<):term->term->bool)
                                                 ((CONS:term->(term)list->(term)list)
                                                  (h:term)
                                                 (t:(term)list))
                                                 (rs:(term)list))
                                        ==> (!(ss:(term)list) 
                                                 (rs:(term)list).
                                                 (!(r:term) 
                                                      (s:term) 
                                                      (t':term).
                                                      (MEM:term->(term)list->bool)
                                                      (r:term)
                                                      (rs:(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (s:term)
                                                      (ss:(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (t':term)
                                                      (t:(term)list) /\
                                                      (t':term) <<
                                                      (s:term) /\
                                                      (s:term) <<
                                                      (r:term)
                                                      ==> (t':term) <<
                                                          (r:term))
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (ss:(term)list)
                                                     (rs:(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (t:(term)list)
                                                     (ss:(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (t:(term)list)
                                                     (rs:(term)list))
                                        ==> (!(r:term) (s:term) 
                                                 (t'':term).
                                                 (MEM:term->(term)list->bool)
                                                 (r:term)
                                                 [] /\
                                                 (MEM:term->(term)list->bool)
                                                 (s:term)
                                                 ((CONS:term->(term)list->(term)list)
                                                  (h':term)
                                                 (t':(term)list)) /\
                                                 (MEM:term->(term)list->bool)
                                                 (t'':term)
                                                 ((CONS:term->(term)list->(term)list)
                                                  (h:term)
                                                 (t:(term)list)) /\
                                                 (t'':term) << (s:term) /\
                                                 (s:term) << (r:term)
                                                 ==> (t'':term) <<
                                                     (r:term))
                                        ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            ((CONS:term->(term)list->(term)list)
                                             (h':term)
                                            (t':(term)list))
                                            []
                                        ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            ((CONS:term->(term)list->(term)list)
                                             (h:term)
                                            (t:(term)list))
                                            ((CONS:term->(term)list->(term)list)
                                             (h':term)
                                            (t':(term)list))
                                        ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            ((CONS:term->(term)list->(term)list)
                                             (h:term)
                                            (t:(term)list))
                                            [] [126]
                                    proof
                                      let h' h be term;
                                      let t' t be (term)list;
                                      assume !(rs:(term)list).
                                                 (!(r:term) (s:term) (t'':term).
                                                      (MEM:term->(term)list->bool)
                                                      (r:term)
                                                      (rs:(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (s:term)
                                                      (t':(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (t'':term)
                                                      ((CONS:term->(term)list->(term)list)
                                                       (h:term)
                                                      (t:(term)list)) /\
                                                      (t'':term) <<
                                                      (s:term) /\
                                                      (s:term) <<
                                                      (r:term)
                                                      ==> (t'':term) <<
                                                          (r:term))
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (t':(term)list)
                                                     (rs:(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     ((CONS:term->(term)list->(term)list)
                                                      (h:term)
                                                     (t:(term)list))
                                                     (t':(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     ((CONS:term->(term)list->(term)list)
                                                      (h:term)
                                                     (t:(term)list))
                                                     (rs:(term)list) [127];
                                      assume !(ss:(term)list) (rs:(term)list).
                                                 (!(r:term) (s:term) (t':term).
                                                      (MEM:term->(term)list->bool)
                                                      (r:term)
                                                      (rs:(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (s:term)
                                                      (ss:(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (t':term)
                                                      (t:(term)list) /\
                                                      (t':term) <<
                                                      (s:term) /\
                                                      (s:term) <<
                                                      (r:term)
                                                      ==> (t':term) <<
                                                          (r:term))
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (ss:(term)list)
                                                     (rs:(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (t:(term)list)
                                                     (ss:(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (t:(term)list)
                                                     (rs:(term)list) [128];
                                    qed
                                      by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [LEX; MEM]),128,127;
                                    !(h':term) (h:term) (h'':term) 
                                        (t':(term)list) (t:(term)list) 
                                        (t'':(term)list).
                                        ((!(r:term) (s:term) 
                                              (t''':term).
                                              (MEM:term->(term)list->bool)
                                              (r:term)
                                              (t'':(term)list) /\
                                              (MEM:term->(term)list->bool)
                                              (s:term)
                                              ((CONS:term->(term)list->(term)list)
                                               (h':term)
                                              (t':(term)list)) /\
                                              (MEM:term->(term)list->bool)
                                              (t''':term)
                                              ((CONS:term->(term)list->(term)list)
                                               (h:term)
                                              (t:(term)list)) /\
                                              (t''':term) << (s:term) /\
                                              (s:term) << (r:term)
                                              ==> (t''':term) <<
                                                  (r:term))
                                         ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                             ((<<):term->term->bool)
                                             ((CONS:term->(term)list->(term)list)
                                              (h':term)
                                             (t':(term)list))
                                             (t'':(term)list)
                                         ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                             ((<<):term->term->bool)
                                             ((CONS:term->(term)list->(term)list)
                                              (h:term)
                                             (t:(term)list))
                                             ((CONS:term->(term)list->(term)list)
                                              (h':term)
                                             (t':(term)list))
                                         ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                             ((<<):term->term->bool)
                                             ((CONS:term->(term)list->(term)list)
                                              (h:term)
                                             (t:(term)list))
                                             (t'':(term)list))
                                        ==> (!(rs:(term)list).
                                                 (!(r:term) 
                                                      (s:term) 
                                                      (t'':term).
                                                      (MEM:term->(term)list->bool)
                                                      (r:term)
                                                      (rs:(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (s:term)
                                                      (t':(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (t'':term)
                                                      ((CONS:term->(term)list->(term)list)
                                                       (h:term)
                                                      (t:(term)list)) /\
                                                      (t'':term) <<
                                                      (s:term) /\
                                                      (s:term) <<
                                                      (r:term)
                                                      ==> (t'':term) <<
                                                          (r:term))
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (t':(term)list)
                                                     (rs:(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     ((CONS:term->(term)list->(term)list)
                                                      (h:term)
                                                     (t:(term)list))
                                                     (t':(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     ((CONS:term->(term)list->(term)list)
                                                      (h:term)
                                                     (t:(term)list))
                                                     (rs:(term)list))
                                        ==> (!(ss:(term)list) 
                                                 (rs:(term)list).
                                                 (!(r:term) 
                                                      (s:term) 
                                                      (t':term).
                                                      (MEM:term->(term)list->bool)
                                                      (r:term)
                                                      (rs:(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (s:term)
                                                      (ss:(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (t':term)
                                                      (t:(term)list) /\
                                                      (t':term) <<
                                                      (s:term) /\
                                                      (s:term) <<
                                                      (r:term)
                                                      ==> (t':term) <<
                                                          (r:term))
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (ss:(term)list)
                                                     (rs:(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (t:(term)list)
                                                     (ss:(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (t:(term)list)
                                                     (rs:(term)list))
                                        ==> (!(r:term) (s:term) 
                                                 (t''':term).
                                                 (MEM:term->(term)list->bool)
                                                 (r:term)
                                                 ((CONS:term->(term)list->(term)list)
                                                  (h'':term)
                                                 (t'':(term)list)) /\
                                                 (MEM:term->(term)list->bool)
                                                 (s:term)
                                                 ((CONS:term->(term)list->(term)list)
                                                  (h':term)
                                                 (t':(term)list)) /\
                                                 (MEM:term->(term)list->bool)
                                                 (t''':term)
                                                 ((CONS:term->(term)list->(term)list)
                                                  (h:term)
                                                 (t:(term)list)) /\
                                                 (t''':term) <<
                                                 (s:term) /\
                                                 (s:term) << (r:term)
                                                 ==> (t''':term) <<
                                                     (r:term))
                                        ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            ((CONS:term->(term)list->(term)list)
                                             (h':term)
                                            (t':(term)list))
                                            ((CONS:term->(term)list->(term)list)
                                             (h'':term)
                                            (t'':(term)list))
                                        ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            ((CONS:term->(term)list->(term)list)
                                             (h:term)
                                            (t:(term)list))
                                            ((CONS:term->(term)list->(term)list)
                                             (h':term)
                                            (t':(term)list))
                                        ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            ((CONS:term->(term)list->(term)list)
                                             (h:term)
                                            (t:(term)list))
                                            ((CONS:term->(term)list->(term)list)
                                             (h'':term)
                                            (t'':(term)list)) [129]
                                    proof
                                      let h' h h'' be term;
                                      let t' t t'' be (term)list;
                                      assume (!(r:term) (s:term) (t''':term).
                                                  (MEM:term->(term)list->bool)
                                                  (r:term)
                                                  (t'':(term)list) /\
                                                  (MEM:term->(term)list->bool)
                                                  (s:term)
                                                  ((CONS:term->(term)list->(term)list)
                                                   (h':term)
                                                  (t':(term)list)) /\
                                                  (MEM:term->(term)list->bool)
                                                  (t''':term)
                                                  ((CONS:term->(term)list->(term)list)
                                                   (h:term)
                                                  (t:(term)list)) /\
                                                  (t''':term) <<
                                                  (s:term) /\
                                                  (s:term) << (r:term)
                                                  ==> (t''':term) <<
                                                      (r:term))
                                             ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                 ((<<):term->term->bool)
                                                 ((CONS:term->(term)list->(term)list)
                                                  (h':term)
                                                 (t':(term)list))
                                                 (t'':(term)list)
                                             ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                 ((<<):term->term->bool)
                                                 ((CONS:term->(term)list->(term)list)
                                                  (h:term)
                                                 (t:(term)list))
                                                 ((CONS:term->(term)list->(term)list)
                                                  (h':term)
                                                 (t':(term)list))
                                             ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                 ((<<):term->term->bool)
                                                 ((CONS:term->(term)list->(term)list)
                                                  (h:term)
                                                 (t:(term)list))
                                                 (t'':(term)list) [130];
                                      assume !(rs:(term)list).
                                                 (!(r:term) (s:term) (t'':term).
                                                      (MEM:term->(term)list->bool)
                                                      (r:term)
                                                      (rs:(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (s:term)
                                                      (t':(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (t'':term)
                                                      ((CONS:term->(term)list->(term)list)
                                                       (h:term)
                                                      (t:(term)list)) /\
                                                      (t'':term) <<
                                                      (s:term) /\
                                                      (s:term) <<
                                                      (r:term)
                                                      ==> (t'':term) <<
                                                          (r:term))
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (t':(term)list)
                                                     (rs:(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     ((CONS:term->(term)list->(term)list)
                                                      (h:term)
                                                     (t:(term)list))
                                                     (t':(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     ((CONS:term->(term)list->(term)list)
                                                      (h:term)
                                                     (t:(term)list))
                                                     (rs:(term)list) [131];
                                      assume !(ss:(term)list) (rs:(term)list).
                                                 (!(r:term) (s:term) (t':term).
                                                      (MEM:term->(term)list->bool)
                                                      (r:term)
                                                      (rs:(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (s:term)
                                                      (ss:(term)list) /\
                                                      (MEM:term->(term)list->bool)
                                                      (t':term)
                                                      (t:(term)list) /\
                                                      (t':term) <<
                                                      (s:term) /\
                                                      (s:term) <<
                                                      (r:term)
                                                      ==> (t':term) <<
                                                          (r:term))
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (ss:(term)list)
                                                     (rs:(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (t:(term)list)
                                                     (ss:(term)list)
                                                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                     ((<<):term->term->bool)
                                                     (t:(term)list)
                                                     (rs:(term)list) [132];
                                      (h:term) << (h'':term)
                                      ==> (h:term) << (h':term)
                                      ==> (h':term) << (h'':term)
                                      ==> (!(r:term) (s:term) 
                                               (t''':term).
                                               ((r:term) = (h'':term) \/
                                                (MEM:term->(term)list->bool)
                                                (r:term)
                                                (t'':(term)list)) /\
                                               ((s:term) = (h':term) \/
                                                (MEM:term->(term)list->bool)
                                                (s:term)
                                                (t':(term)list)) /\
                                               ((t''':term) = (h:term) \/
                                                (MEM:term->(term)list->bool)
                                                (t''':term)
                                                (t:(term)list)) /\
                                               (t''':term) << (s:term) /\
                                               (s:term) << (r:term)
                                               ==> (t''':term) <<
                                                   (r:term))
                                      ==> (LENGTH:(term)list->num)
                                          (t':(term)list) =
                                          (LENGTH:(term)list->num)
                                          (t'':(term)list)
                                      ==> (LENGTH:(term)list->num)
                                          (t:(term)list) =
                                          (LENGTH:(term)list->num)
                                          (t':(term)list)
                                      ==> (LENGTH:(term)list->num)
                                          (t:(term)list) =
                                          (LENGTH:(term)list->num)
                                          (t'':(term)list) [133]
                                      proof
                                        assume (h:term) << (h'':term) [134];
                                        assume (h:term) << (h':term) [135];
                                        assume (h':term) << (h'':term) [136];
                                      qed
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (TRY (ASM (GEN_MESON_TAC 0 15 1) [LEX_LENGTH])),132,131,130,136,135,134;
                                      ~((h:term) << (h'':term))
                                      ==> (h:term) << (h':term)
                                      ==> (h':term) << (h'':term)
                                      ==> (!(r:term) (s:term) 
                                               (t''':term).
                                               ((r:term) = (h'':term) \/
                                                (MEM:term->(term)list->bool)
                                                (r:term)
                                                (t'':(term)list)) /\
                                               ((s:term) = (h':term) \/
                                                (MEM:term->(term)list->bool)
                                                (s:term)
                                                (t':(term)list)) /\
                                               ((t''':term) = (h:term) \/
                                                (MEM:term->(term)list->bool)
                                                (t''':term)
                                                (t:(term)list)) /\
                                               (t''':term) << (s:term) /\
                                               (s:term) << (r:term)
                                               ==> (t''':term) <<
                                                   (r:term))
                                      ==> (LENGTH:(term)list->num)
                                          (t':(term)list) =
                                          (LENGTH:(term)list->num)
                                          (t'':(term)list)
                                      ==> (LENGTH:(term)list->num)
                                          (t:(term)list) =
                                          (LENGTH:(term)list->num)
                                          (t':(term)list)
                                      ==> (h:term) = (h'':term) /\
                                          (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                          ((<<):term->term->bool)
                                          (t:(term)list)
                                          (t'':(term)list) [137]
                                      proof
                                        assume ~((h:term) <<
                                                 (h'':term)) [138];
                                        assume (h:term) << (h':term) [139];
                                        assume (h':term) << (h'':term) [140];
                                      qed
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (TRY (ASM (GEN_MESON_TAC 0 15 1) [LEX_LENGTH])),132,131,130,140,139,138;
                                      (h:term) << (h'':term)
                                      ==> ~((h:term) << (h':term))
                                      ==> (h':term) << (h'':term)
                                      ==> (!(r:term) (s:term) 
                                               (t''':term).
                                               ((r:term) = (h'':term) \/
                                                (MEM:term->(term)list->bool)
                                                (r:term)
                                                (t'':(term)list)) /\
                                               ((s:term) = (h':term) \/
                                                (MEM:term->(term)list->bool)
                                                (s:term)
                                                (t':(term)list)) /\
                                               ((t''':term) = (h:term) \/
                                                (MEM:term->(term)list->bool)
                                                (t''':term)
                                                (t:(term)list)) /\
                                               (t''':term) << (s:term) /\
                                               (s:term) << (r:term)
                                               ==> (t''':term) <<
                                                   (r:term))
                                      ==> (LENGTH:(term)list->num)
                                          (t':(term)list) =
                                          (LENGTH:(term)list->num)
                                          (t'':(term)list)
                                      ==> (h:term) = (h':term) /\
                                          (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                          ((<<):term->term->bool)
                                          (t:(term)list)
                                          (t':(term)list)
                                      ==> (LENGTH:(term)list->num)
                                          (t:(term)list) =
                                          (LENGTH:(term)list->num)
                                          (t'':(term)list) [141]
                                      proof
                                        assume (h:term) << (h'':term) [142];
                                        assume ~((h:term) << (h':term)) [143];
                                        assume (h':term) << (h'':term) [144];
                                      qed
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (TRY (ASM (GEN_MESON_TAC 0 15 1) [LEX_LENGTH])),132,131,130,144,143,142;
                                      ~((h:term) << (h'':term))
                                      ==> ~((h:term) << (h':term))
                                      ==> (h':term) << (h'':term)
                                      ==> (!(r:term) (s:term) 
                                               (t''':term).
                                               ((r:term) = (h'':term) \/
                                                (MEM:term->(term)list->bool)
                                                (r:term)
                                                (t'':(term)list)) /\
                                               ((s:term) = (h':term) \/
                                                (MEM:term->(term)list->bool)
                                                (s:term)
                                                (t':(term)list)) /\
                                               ((t''':term) = (h:term) \/
                                                (MEM:term->(term)list->bool)
                                                (t''':term)
                                                (t:(term)list)) /\
                                               (t''':term) << (s:term) /\
                                               (s:term) << (r:term)
                                               ==> (t''':term) <<
                                                   (r:term))
                                      ==> (LENGTH:(term)list->num)
                                          (t':(term)list) =
                                          (LENGTH:(term)list->num)
                                          (t'':(term)list)
                                      ==> (h:term) = (h':term) /\
                                          (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                          ((<<):term->term->bool)
                                          (t:(term)list)
                                          (t':(term)list)
                                      ==> (h:term) = (h'':term) /\
                                          (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                          ((<<):term->term->bool)
                                          (t:(term)list)
                                          (t'':(term)list) [145]
                                      proof
                                        assume ~((h:term) <<
                                                 (h'':term)) [146];
                                        assume ~((h:term) << (h':term)) [147];
                                        assume (h':term) << (h'':term) [148];
                                      qed
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (TRY (ASM (GEN_MESON_TAC 0 15 1) [LEX_LENGTH])),132,131,130,148,147,146;
                                      (h:term) << (h'':term)
                                      ==> (h:term) << (h':term)
                                      ==> ~((h':term) << (h'':term))
                                      ==> (!(r:term) (s:term) 
                                               (t''':term).
                                               ((r:term) = (h'':term) \/
                                                (MEM:term->(term)list->bool)
                                                (r:term)
                                                (t'':(term)list)) /\
                                               ((s:term) = (h':term) \/
                                                (MEM:term->(term)list->bool)
                                                (s:term)
                                                (t':(term)list)) /\
                                               ((t''':term) = (h:term) \/
                                                (MEM:term->(term)list->bool)
                                                (t''':term)
                                                (t:(term)list)) /\
                                               (t''':term) << (s:term) /\
                                               (s:term) << (r:term)
                                               ==> (t''':term) <<
                                                   (r:term))
                                      ==> (h':term) = (h'':term) /\
                                          (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                          ((<<):term->term->bool)
                                          (t':(term)list)
                                          (t'':(term)list)
                                      ==> (LENGTH:(term)list->num)
                                          (t:(term)list) =
                                          (LENGTH:(term)list->num)
                                          (t':(term)list)
                                      ==> (LENGTH:(term)list->num)
                                          (t:(term)list) =
                                          (LENGTH:(term)list->num)
                                          (t'':(term)list) [149]
                                      proof
                                        assume (h:term) << (h'':term) [150];
                                        assume (h:term) << (h':term) [151];
                                        assume ~((h':term) <<
                                                 (h'':term)) [152];
                                      qed
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (TRY (ASM (GEN_MESON_TAC 0 15 1) [LEX_LENGTH])),132,131,130,152,151,150;
                                      ~((h:term) << (h'':term))
                                      ==> (h:term) << (h':term)
                                      ==> ~((h':term) << (h'':term))
                                      ==> (!(r:term) (s:term) 
                                               (t''':term).
                                               ((r:term) = (h'':term) \/
                                                (MEM:term->(term)list->bool)
                                                (r:term)
                                                (t'':(term)list)) /\
                                               ((s:term) = (h':term) \/
                                                (MEM:term->(term)list->bool)
                                                (s:term)
                                                (t':(term)list)) /\
                                               ((t''':term) = (h:term) \/
                                                (MEM:term->(term)list->bool)
                                                (t''':term)
                                                (t:(term)list)) /\
                                               (t''':term) << (s:term) /\
                                               (s:term) << (r:term)
                                               ==> (t''':term) <<
                                                   (r:term))
                                      ==> (h':term) = (h'':term) /\
                                          (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                          ((<<):term->term->bool)
                                          (t':(term)list)
                                          (t'':(term)list)
                                      ==> (LENGTH:(term)list->num)
                                          (t:(term)list) =
                                          (LENGTH:(term)list->num)
                                          (t':(term)list)
                                      ==> (h:term) = (h'':term) /\
                                          (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                          ((<<):term->term->bool)
                                          (t:(term)list)
                                          (t'':(term)list) [153]
                                      proof
                                        assume ~((h:term) <<
                                                 (h'':term)) [154];
                                        assume (h:term) << (h':term) [155];
                                        assume ~((h':term) <<
                                                 (h'':term)) [156];
                                      qed
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (TRY (ASM (GEN_MESON_TAC 0 15 1) [LEX_LENGTH])),132,131,130,156,155,154;
                                      (h:term) << (h'':term)
                                      ==> ~((h:term) << (h':term))
                                      ==> ~((h':term) << (h'':term))
                                      ==> (!(r:term) (s:term) 
                                               (t''':term).
                                               ((r:term) = (h'':term) \/
                                                (MEM:term->(term)list->bool)
                                                (r:term)
                                                (t'':(term)list)) /\
                                               ((s:term) = (h':term) \/
                                                (MEM:term->(term)list->bool)
                                                (s:term)
                                                (t':(term)list)) /\
                                               ((t''':term) = (h:term) \/
                                                (MEM:term->(term)list->bool)
                                                (t''':term)
                                                (t:(term)list)) /\
                                               (t''':term) << (s:term) /\
                                               (s:term) << (r:term)
                                               ==> (t''':term) <<
                                                   (r:term))
                                      ==> (h':term) = (h'':term) /\
                                          (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                          ((<<):term->term->bool)
                                          (t':(term)list)
                                          (t'':(term)list)
                                      ==> (h:term) = (h':term) /\
                                          (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                          ((<<):term->term->bool)
                                          (t:(term)list)
                                          (t':(term)list)
                                      ==> (LENGTH:(term)list->num)
                                          (t:(term)list) =
                                          (LENGTH:(term)list->num)
                                          (t'':(term)list) [157]
                                      proof
                                        assume (h:term) << (h'':term) [158];
                                        assume ~((h:term) << (h':term)) [159];
                                        assume ~((h':term) <<
                                                 (h'':term)) [160];
                                      qed
                                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (TRY (ASM (GEN_MESON_TAC 0 15 1) [LEX_LENGTH])),132,131,130,160,159,158;
                                      ~((h:term) << (h'':term))
                                      ==> ~((h:term) << (h':term))
                                      ==> ~((h':term) << (h'':term))
                                      ==> (!(r:term) (s:term) 
                                               (t''':term).
                                               ((r:term) = (h'':term) \/
                                                (MEM:term->(term)list->bool)
                                                (r:term)
                                                (t'':(term)list)) /\
                                               ((s:term) = (h':term) \/
                                                (MEM:term->(term)list->bool)
                                                (s:term)
                                                (t':(term)list)) /\
                                               ((t''':term) = (h:term) \/
                                                (MEM:term->(term)list->bool)
                                                (t''':term)
                                                (t:(term)list)) /\
                                               (t''':term) << (s:term) /\
                                               (s:term) << (r:term)
                                               ==> (t''':term) <<
                                                   (r:term))
                                      ==> (h':term) = (h'':term) /\
                                          (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                          ((<<):term->term->bool)
                                          (t':(term)list)
                                          (t'':(term)list)
                                      ==> (h:term) = (h':term) /\
                                          (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                          ((<<):term->term->bool)
                                          (t:(term)list)
                                          (t':(term)list)
                                      ==> (h:term) = (h'':term) /\
                                          (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                          ((<<):term->term->bool)
                                          (t:(term)list)
                                          (t'':(term)list) [161]
                                      proof
                                        assume ~((h:term) <<
                                                 (h'':term)) [162];
                                        assume ~((h:term) << (h':term)) [163];
                                        assume ~((h':term) <<
                                                 (h'':term)) [164];
                                        (!(r:term) (s:term) (t''':term).
                                             ((r:term) = (h'':term) \/
                                              (MEM:term->(term)list->bool)
                                              (r:term)
                                              (t'':(term)list)) /\
                                             ((s:term) = (h':term) \/
                                              (MEM:term->(term)list->bool)
                                              (s:term)
                                              (t':(term)list)) /\
                                             ((t''':term) = (h:term) \/
                                              (MEM:term->(term)list->bool)
                                              (t''':term)
                                              (t:(term)list)) /\
                                             (t''':term) << (s:term) /\
                                             (s:term) << (r:term)
                                             ==> (t''':term) <<
                                                 (r:term))
                                        ==> (h':term) = (h'':term) /\
                                            (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            (t':(term)list)
                                            (t'':(term)list)
                                        ==> (h:term) = (h':term) /\
                                            (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            (t:(term)list)
                                            (t':(term)list)
                                        ==> (h:term) = (h'':term) /\
                                            (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            (t:(term)list)
                                            (t'':(term)list) [165]
                                        proof
                                          assume !(r:term) (s:term) (t''':term).
                                                     ((r:term) =
                                                      (h'':term) \/
                                                      (MEM:term->(term)list->bool)
                                                      (r:term)
                                                      (t'':(term)list)) /\
                                                     ((s:term) =
                                                      (h':term) \/
                                                      (MEM:term->(term)list->bool)
                                                      (s:term)
                                                      (t':(term)list)) /\
                                                     ((t''':term) =
                                                      (h:term) \/
                                                      (MEM:term->(term)list->bool)
                                                      (t''':term)
                                                      (t:(term)list)) /\
                                                     (t''':term) <<
                                                     (s:term) /\
                                                     (s:term) <<
                                                     (r:term)
                                                     ==> (t''':term) <<
                                                         (r:term) [166];
                                          !(r:term) (s:term) (t''':term).
                                              (MEM:term->(term)list->bool)
                                              (r:term)
                                              (t'':(term)list) /\
                                              (MEM:term->(term)list->bool)
                                              (s:term)
                                              (t':(term)list) /\
                                              (MEM:term->(term)list->bool)
                                              (t''':term)
                                              (t:(term)list) /\
                                              (t''':term) << (s:term) /\
                                              (s:term) << (r:term)
                                              ==> (t''':term) <<
                                                  (r:term) [167]
                                            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),132,131,130,164,163,162,166;
                                          (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                          ((<<):term->term->bool)
                                          (t':(term)list)
                                          (t'':(term)list)
                                          ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                              ((<<):term->term->bool)
                                              (t:(term)list)
                                              (t':(term)list)
                                          ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                              ((<<):term->term->bool)
                                              (t:(term)list)
                                              (t'':(term)list) [168]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),132,131,130,164,163,162,166,167;
                                          ((h':term) = (h'':term) /\
                                           (h:term) = (h':term)
                                           ==> (h:term) = (h'':term)) /\
                                          ((LEX:(term->term->bool)->(term)list->(term)list->bool)
                                           ((<<):term->term->bool)
                                           (t':(term)list)
                                           (t'':(term)list)
                                           ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                               ((<<):term->term->bool)
                                               (t:(term)list)
                                               (t':(term)list)
                                           ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                               ((<<):term->term->bool)
                                               (t:(term)list)
                                               (t'':(term)list)) [169]
                                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (SIMP_TAC []),132,131,130,164,163,162,166,168;
                                        qed
                                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC
  (TAUT
     (parse_term
        "(a1 /\\ a2 ==> a3) /\\ (b1 ==> b2 ==> b3)\n                     ==> a1 /\\ b1 ==> a2 /\\ b2 ==> a3 /\\ b3"))),132,131,130,164,163,162,166,169;
                                      qed
                                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (TRY (ASM (GEN_MESON_TAC 0 15 1) [LEX_LENGTH])),132,131,130,164,163,162,165;
                                      (!(r:term) (s:term) (t''':term).
                                           ((r:term) = (h'':term) \/
                                            (MEM:term->(term)list->bool)
                                            (r:term)
                                            (t'':(term)list)) /\
                                           ((s:term) = (h':term) \/
                                            (MEM:term->(term)list->bool)
                                            (s:term)
                                            (t':(term)list)) /\
                                           ((t''':term) = (h:term) \/
                                            (MEM:term->(term)list->bool)
                                            (t''':term)
                                            (t:(term)list)) /\
                                           (t''':term) << (s:term) /\
                                           (s:term) << (r:term)
                                           ==> (t''':term) << (r:term))
                                      ==> (if (h':term) << (h'':term)
                                           then (LENGTH:(term)list->num)
                                                (t':(term)list) =
                                                (LENGTH:(term)list->num)
                                                (t'':(term)list)
                                           else (h':term) = (h'':term) /\
                                                (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                ((<<):term->term->bool)
                                                (t':(term)list)
                                                (t'':(term)list))
                                      ==> (if (h:term) << (h':term)
                                           then (LENGTH:(term)list->num)
                                                (t:(term)list) =
                                                (LENGTH:(term)list->num)
                                                (t':(term)list)
                                           else (h:term) = (h':term) /\
                                                (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                ((<<):term->term->bool)
                                                (t:(term)list)
                                                (t':(term)list))
                                      ==> (if (h:term) << (h'':term)
                                           then (LENGTH:(term)list->num)
                                                (t:(term)list) =
                                                (LENGTH:(term)list->num)
                                                (t'':(term)list)
                                           else (h:term) = (h'':term) /\
                                                (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                                ((<<):term->term->bool)
                                                (t:(term)list)
                                                (t'':(term)list)) [170]
                                        by MIZ3_HOL_BRANCHES [""; ""; ""] 8 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),132,131,130,133,137,141,145,149,153,157,161;
                                    qed
                                      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LEX; MEM]),132,131,130,170;
                                    !(ts:(term)list) (ss:(term)list) 
                                        (rs:(term)list).
                                        (!(r:term) (s:term) 
                                             (t:term).
                                             (MEM:term->(term)list->bool)
                                             (r:term)
                                             (rs:(term)list) /\
                                             (MEM:term->(term)list->bool)
                                             (s:term)
                                             (ss:(term)list) /\
                                             (MEM:term->(term)list->bool)
                                             (t:term)
                                             (ts:(term)list) /\
                                             (t:term) << (s:term) /\
                                             (s:term) << (r:term)
                                             ==> (t:term) << (r:term))
                                        ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            (ss:(term)list)
                                            (rs:(term)list)
                                        ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            (ts:(term)list)
                                            (ss:(term)list)
                                        ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                            ((<<):term->term->bool)
                                            (ts:(term)list)
                                            (rs:(term)list) [171]
                                      by MIZ3_HOL_BRANCHES [] 8 (REPEAT LIST_INDUCT_TAC),113,114,116,118,121,123,126,129;
                                    (!(r:term) (s:term) (t:term).
                                         (MEM:term->(term)list->bool)
                                         (r:term)
                                         (rs:(term)list) /\
                                         (MEM:term->(term)list->bool)
                                         (s:term)
                                         (ss:(term)list) /\
                                         (MEM:term->(term)list->bool)
                                         (t:term)
                                         (ts:(term)list) /\
                                         (t:term) << (s:term) /\
                                         (s:term) << (r:term)
                                         ==> (t:term) << (r:term))
                                    ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                        ((<<):term->term->bool)
                                        (ss:(term)list)
                                        (rs:(term)list)
                                    ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                        ((<<):term->term->bool)
                                        (ts:(term)list)
                                        (ss:(term)list)
                                    ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                        ((<<):term->term->bool)
                                        (ts:(term)list)
                                        (rs:(term)list) [172] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (MAP_EVERY (fun s -> SPEC_TAC (s, s))
  [parse_term "rs:term list";
  parse_term "ss:term list";
  parse_term "ts:term list"]),37,57,63,78,84,90,171;
                                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                    ((<<):term->term->bool)
                                    (ss:(term)list)
                                    (rs:(term)list)
                                    ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                        ((<<):term->term->bool)
                                        (ts:(term)list)
                                        (ss:(term)list)
                                    ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                        ((<<):term->term->bool)
                                        (ts:(term)list)
                                        (rs:(term)list) [173] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!r s t. MEM r rs /\\ MEM s ss /\\ MEM t ts /\\\n            t << s /\\ s << r ==> t << r")
  MP_TAC),37,57,63,78,84,90,112,172;
                                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                    ((<<):term->term->bool)
                                    (ts:(term)list)
                                    (ss:(term)list)
                                    ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                        ((<<):term->term->bool)
                                        (ts:(term)list)
                                        (rs:(term)list) [174]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC CONJUNCT2)),37,57,63,78,84,90,94,173;
                                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                    ((<<):term->term->bool)
                                    (ts:(term)list)
                                    (rs:(term)list) [175]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC CONJUNCT2)),37,57,63,78,84,90,94,98,174;
                                    (h:num) = (f:num) /\
                                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                    ((<<):term->term->bool)
                                    (ts:(term)list)
                                    (rs:(term)list) [176]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),37,57,63,78,84,90,94,98,175;
                                    ((h:num) < (f:num) \/
                                     (h:num) = (f:num) /\
                                     (LENGTH:(term)list->num)
                                     (ts:(term)list) <
                                     (LENGTH:(term)list->num)
                                     (rs:(term)list)) \/
                                    (h:num) = (f:num) /\
                                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                    ((<<):term->term->bool)
                                    (ts:(term)list)
                                    (rs:(term)list) [177]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),37,57,63,78,84,90,94,98,176;
                                    (?(gi:term).
                                         (MEM:term->(term)list->bool)
                                         (gi:term)
                                         (rs:(term)list) /\
                                         ((Fn:num->(term)list->term)
                                          (h:num)
                                          (ts:(term)list) <<
                                          (gi:term) \/
                                          (Fn:num->(term)list->term)
                                          (h:num)
                                          (ts:(term)list) =
                                          (gi:term))) \/
                                    ((h:num) < (f:num) \/
                                     (h:num) = (f:num) /\
                                     (LENGTH:(term)list->num)
                                     (ts:(term)list) <
                                     (LENGTH:(term)list->num)
                                     (rs:(term)list)) \/
                                    (h:num) = (f:num) /\
                                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                    ((<<):term->term->bool)
                                    (ts:(term)list)
                                    (rs:(term)list) [178]
                                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (DISJ2_TAC),37,57,63,78,84,90,94,98,177;
                                  qed
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),37,57,63,78,84,90,94,98,178;
                                  ((h:num) < (g:num) \/
                                   (h:num) = (g:num) /\
                                   (LENGTH:(term)list->num)
                                   (ts:(term)list) <
                                   (LENGTH:(term)list->num)
                                   (ss:(term)list)) \/
                                  (h:num) = (g:num) /\
                                  (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                  ((<<):term->term->bool)
                                  (ts:(term)list)
                                  (ss:(term)list)
                                  ==> (?(gi:term).
                                           (MEM:term->(term)list->bool)
                                           (gi:term)
                                           (rs:(term)list) /\
                                           ((Fn:num->(term)list->term)
                                            (h:num)
                                            (ts:(term)list) <<
                                            (gi:term) \/
                                            (Fn:num->(term)list->term)
                                            (h:num)
                                            (ts:(term)list) =
                                            (gi:term))) \/
                                      ((h:num) < (f:num) \/
                                       (h:num) = (f:num) /\
                                       (LENGTH:(term)list->num)
                                       (ts:(term)list) <
                                       (LENGTH:(term)list->num)
                                       (rs:(term)list)) \/
                                      (h:num) = (f:num) /\
                                      (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                      ((<<):term->term->bool)
                                      (ts:(term)list)
                                      (rs:(term)list) [179]
                                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (DISCH_THEN DISJ_CASES_TAC),37,57,63,78,84,90,94,95,97;
                                qed
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),37,57,63,78,84,90,94,179;
                                ((g:num) < (f:num) \/
                                 (g:num) = (f:num) /\
                                 (LENGTH:(term)list->num)
                                 (ss:(term)list) <
                                 (LENGTH:(term)list->num)
                                 (rs:(term)list)) \/
                                (g:num) = (f:num) /\
                                (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                ((<<):term->term->bool)
                                (ss:(term)list)
                                (rs:(term)list)
                                ==> ((h:num) < (g:num) \/
                                     (h:num) = (g:num) /\
                                     (LENGTH:(term)list->num)
                                     (ts:(term)list) <
                                     (LENGTH:(term)list->num)
                                     (ss:(term)list)) \/
                                    (h:num) = (g:num) /\
                                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                    ((<<):term->term->bool)
                                    (ts:(term)list)
                                    (ss:(term)list)
                                ==> (?(gi:term).
                                         (MEM:term->(term)list->bool)
                                         (gi:term)
                                         (rs:(term)list) /\
                                         ((Fn:num->(term)list->term)
                                          (h:num)
                                          (ts:(term)list) <<
                                          (gi:term) \/
                                          (Fn:num->(term)list->term)
                                          (h:num)
                                          (ts:(term)list) =
                                          (gi:term))) \/
                                    ((h:num) < (f:num) \/
                                     (h:num) = (f:num) /\
                                     (LENGTH:(term)list->num)
                                     (ts:(term)list) <
                                     (LENGTH:(term)list->num)
                                     (rs:(term)list)) \/
                                    (h:num) = (f:num) /\
                                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                    ((<<):term->term->bool)
                                    (ts:(term)list)
                                    (rs:(term)list) [180]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (DISCH_THEN DISJ_CASES_TAC),37,57,63,78,84,90,91,93;
                                (?(gi:term).
                                     (MEM:term->(term)list->bool)
                                     (gi:term)
                                     (rs:(term)list) /\
                                     ((Fn:num->(term)list->term)
                                      (g:num)
                                      (ss:(term)list) <<
                                      (gi:term) \/
                                      (Fn:num->(term)list->term)
                                      (g:num)
                                      (ss:(term)list) =
                                      (gi:term))) \/
                                (!(fi:term).
                                     (MEM:term->(term)list->bool)
                                     (fi:term)
                                     (ss:(term)list)
                                     ==> (fi:term) <<
                                         (Fn:num->(term)list->term)
                                         (f:num)
                                         (rs:(term)list)) /\
                                (((g:num) < (f:num) \/
                                  (g:num) = (f:num) /\
                                  (LENGTH:(term)list->num)
                                  (ss:(term)list) <
                                  (LENGTH:(term)list->num)
                                  (rs:(term)list)) \/
                                 (g:num) = (f:num) /\
                                 (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                 ((<<):term->term->bool)
                                 (ss:(term)list)
                                 (rs:(term)list))
                                ==> (?(gi:term).
                                         (MEM:term->(term)list->bool)
                                         (gi:term)
                                         (ss:(term)list) /\
                                         ((Fn:num->(term)list->term)
                                          (h:num)
                                          (ts:(term)list) <<
                                          (gi:term) \/
                                          (Fn:num->(term)list->term)
                                          (h:num)
                                          (ts:(term)list) =
                                          (gi:term))) \/
                                    (!(fi:term).
                                         (MEM:term->(term)list->bool)
                                         (fi:term)
                                         (ts:(term)list)
                                         ==> (fi:term) <<
                                             (Fn:num->(term)list->term)
                                             (g:num)
                                             (ss:(term)list)) /\
                                    (((h:num) < (g:num) \/
                                      (h:num) = (g:num) /\
                                      (LENGTH:(term)list->num)
                                      (ts:(term)list) <
                                      (LENGTH:(term)list->num)
                                      (ss:(term)list)) \/
                                     (h:num) = (g:num) /\
                                     (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                     ((<<):term->term->bool)
                                     (ts:(term)list)
                                     (ss:(term)list))
                                ==> (?(gi:term).
                                         (MEM:term->(term)list->bool)
                                         (gi:term)
                                         (rs:(term)list) /\
                                         ((Fn:num->(term)list->term)
                                          (h:num)
                                          (ts:(term)list) <<
                                          (gi:term) \/
                                          (Fn:num->(term)list->term)
                                          (h:num)
                                          (ts:(term)list) =
                                          (gi:term))) \/
                                    (!(fi:term).
                                         (MEM:term->(term)list->bool)
                                         (fi:term)
                                         (ts:(term)list)
                                         ==> (fi:term) <<
                                             (Fn:num->(term)list->term)
                                             (f:num)
                                             (rs:(term)list)) /\
                                    (((h:num) < (f:num) \/
                                      (h:num) = (f:num) /\
                                      (LENGTH:(term)list->num)
                                      (ts:(term)list) <
                                      (LENGTH:(term)list->num)
                                      (rs:(term)list)) \/
                                     (h:num) = (f:num) /\
                                     (LEX:(term->term->bool)->(term)list->(term)list->bool)
                                     ((<<):term->term->bool)
                                     (ts:(term)list)
                                     (rs:(term)list)) [181]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),37,57,63,78,84,90,180;
                                (Fn:num->(term)list->term) (g:num)
                                (ss:(term)list) <<
                                (Fn:num->(term)list->term) (f:num)
                                (rs:(term)list)
                                ==> (Fn:num->(term)list->term) (h:num)
                                    (ts:(term)list) <<
                                    (Fn:num->(term)list->term) (g:num)
                                    (ss:(term)list)
                                ==> (Fn:num->(term)list->term) (h:num)
                                    (ts:(term)list) <<
                                    (Fn:num->(term)list->term) (f:num)
                                    (rs:(term)list) [182]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [LPO_CASES]),37,57,63,78,84,90,181;
                                (Fn:num->(term)list->term) (h:num)
                                (ts:(term)list) <<
                                (Fn:num->(term)list->term) (g:num)
                                (ss:(term)list)
                                ==> (Fn:num->(term)list->term) (h:num)
                                    (ts:(term)list) <<
                                    (Fn:num->(term)list->term) (f:num)
                                    (rs:(term)list) [183]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "Fn g ss << Fn f rs")),37,35,57,63,78,84,90,182;
                                (Fn:num->(term)list->term) (h:num)
                                (ts:(term)list) <<
                                (Fn:num->(term)list->term) (f:num)
                                (rs:(term)list) [184]
                                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "Fn h ts << Fn g ss")),37,36,35,57,63,78,84,90,183;
                              qed
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),37,36,35,57,63,78,84,90,184;
                              (Fn:num->(term)list->term) (h:num)
                              (ts:(term)list) <<
                              (Fn:num->(term)list->term) (f:num)
                              (rs:(term)list) [185]
                                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!ti. MEM ti ts ==> ti << Fn f rs") ASSUME_TAC),37,36,35,57,63,78,84,85,89;
                            qed
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),37,36,35,57,63,78,84,185;
                            (Fn:num->(term)list->term) (h:num)
                            (ts:(term)list) <<
                            (Fn:num->(term)list->term) (f:num)
                            (rs:(term)list) [186]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!ti. MEM ti ts ==> ti << Fn g ss") ASSUME_TAC),37,36,35,57,63,78,82,83;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ALL_TAC),37,36,35,57,63,78,186;
                          (Fn:num->(term)list->term) (h:num)
                          (ts:(term)list) <<
                          (Fn:num->(term)list->term) (f:num)
                          (rs:(term)list) [187]
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (ASM_CASES_TAC
  (parse_term "?si. MEM si ss /\\ (Fn h ts << si \\/ (Fn h ts = si))")),37,36,35,57,63,64,77;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),37,36,35,57,63,187;
                        (Fn:num->(term)list->term) (h:num)
                        (ts:(term)list) <<
                        (Fn:num->(term)list->term) (f:num)
                        (rs:(term)list) [188]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!si. MEM si ss ==> si << Fn f rs") ASSUME_TAC),37,36,35,57,61,62;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ALL_TAC),37,36,35,57,188;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC
  (parse_term "?ri. MEM ri rs /\\ (Fn g ss << ri \\/ (Fn g ss = ri))")),37,36,35,38,56;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [IMP_IMP])),33,32,31,34;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [RIGHT_IMP_FORALL_THM])),26,29,28,30;
              qed by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),26,27;
              (?(s':num) (l:(term)list).
                   (s:term) =
                   (Fn:num->(term)list->term) (s':num) (l:(term)list))
              ==> (Fn:num->(term)list->term) (h:num) (ts:(term)list) <<
                  (s:term) /\
                  (s:term) <<
                  (Fn:num->(term)list->term) (f:num) (rs:(term)list)
              ==> (Fn:num->(term)list->term) (h:num) (ts:(term)list) <<
                  (Fn:num->(term)list->term) (f:num) (rs:(term)list) [189] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "g:num")
     (X_CHOOSE_THEN (parse_term "ss:term list") SUBST_ALL_TAC))),23,25;
            qed
              by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_THEN MP_TAC (SPEC (parse_term "s:term") term_CASES)),23,24,189;
            (?(s:num) (l:(term)list).
                 (r:term) =
                 (Fn:num->(term)list->term) (s:num) (l:(term)list))
            ==> (Fn:num->(term)list->term) (h:num) (ts:(term)list) <<
                (s:term) /\
                (s:term) << (r:term)
            ==> (Fn:num->(term)list->term) (h:num) (ts:(term)list) <<
                (r:term) [190] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "f:num")
     (X_CHOOSE_THEN (parse_term "rs:term list") SUBST_ALL_TAC))),20,22;
          qed
            by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_THEN MP_TAC (SPEC (parse_term "r:term") term_CASES)),20,21,190;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (CONJUNCTS_THEN2 ((o) SUBST_ALL_TAC SYM) MP_TAC)),4,19;
        (?(s:num) (l:(term)list).
             (t:term) =
             (Fn:num->(term)list->term) (s:num) (l:(term)list))
        ==> (termsize:term->num) (r:term) +
            (termsize:term->num) (s:term) +
            (termsize:term->num) (t:term) =
            (n:num) /\
            (t:term) << (s:term) /\
            (s:term) << (r:term)
        ==> (t:term) << (r:term) [191] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "h:num")
     (X_CHOOSE_THEN (parse_term "ts:term list") SUBST_ALL_TAC))),4,18;
      qed
        by MIZ3_HOL_BRANCHES [""] 2 (DISJ_CASES_THEN MP_TAC (SPEC (parse_term "t:term") term_CASES)),4,17,191;
    qed by MIZ3_HOL_BRANCHES [""] 1 (REPEAT GEN_TAC),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),2;
|miz}));;

let LPO_TRANS = Miz3_inline.prove
 (`!s t u. s << t /\ t << u ==> s << u`,
  ("@binding:Logic/lpo.ml:547:4:LPO_TRANS:0", {miz|!(s:term) (t:term) (u:term).
    (s:term) << (t:term) /\ (t:term) << (u:term)
    ==> (s:term) << (u:term) [1] by MESON_TAC [LPO_TRANS_INDUCT];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* LPO has the subterm property.                                             *)
(* ------------------------------------------------------------------------- *)

let LPO_SUBTERM_LEMMA = Miz3_inline.prove
 (`!f args a. MEM a args ==> a << Fn f args`,
  ("@binding:Logic/lpo.ml:555:4:LPO_SUBTERM_LEMMA:0", {miz|!(f:num) (args:(term)list) (a:term).
    (MEM:term->(term)list->bool) (a:term) (args:(term)list)
    ==> (a:term) <<
        (Fn:num->(term)list->term) (f:num) (args:(term)list) [1]
proof
  let f be num;
  !(args:(term)list) (a:term).
      (MEM:term->(term)list->bool) (a:term) (args:(term)list)
      ==> (a:term) <<
          (Fn:num->(term)list->term) (f:num) (args:(term)list) [2]
  proof
    let args be (term)list;
    !(x:num).
        (MEM:term->(term)list->bool) ((V:num->term) (x:num))
        (args:(term)list)
        ==> (?(x':num->bool).
                 (x:num) IN (x':num->bool) /\
                 (?(x:term).
                      (MEM:term->(term)list->bool) (x:term)
                      (args:(term)list) /\
                      (x':num->bool) = (FVT:term->num->bool) (x:term))) /\
            ~((Fn:num->(term)list->term) (f:num) (args:(term)list) =
              (V:num->term) (x:num)) [3]
    proof
      let x be num;
      (MEM:term->(term)list->bool) ((V:num->term) (x:num))
      (args:(term)list)
      ==> (?(x':num->bool).
               (x:num) IN (x':num->bool) /\
               (?(x:term).
                    (MEM:term->(term)list->bool) (x:term)
                    (args:(term)list) /\
                    (x':num->bool) = (FVT:term->num->bool) (x:term))) /\
          ~((Fn:num->(term)list->term) (f:num) (args:(term)list) =
            (V:num->term) (x:num)) [4]
      proof
        assume (MEM:term->(term)list->bool) ((V:num->term) (x:num))
               (args:(term)list) [5];
        (MEM:term->(term)list->bool) ((V:num->term) (x:num))
        (args:(term)list) /\
        {(x:num)} = (FVT:term->num->bool) ((V:num->term) (x:num)) [6]
          by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [FVT]),5;
        ?(x':term).
            (MEM:term->(term)list->bool) (x':term) (args:(term)list) /\
            {(x:num)} = (FVT:term->num->bool) (x':term) [7]
          by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "V x")),5,6;
        (x:num) IN (FVT:term->num->bool) ((V:num->term) (x:num)) /\
        (?(x':term).
             (MEM:term->(term)list->bool) (x':term) (args:(term)list) /\
             (FVT:term->num->bool) ((V:num->term) (x:num)) =
             (FVT:term->num->bool) (x':term)) [8]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FVT; IN_SING]),5,7;
        ?(x':num->bool).
            (x:num) IN (x':num->bool) /\
            (?(x:term).
                 (MEM:term->(term)list->bool) (x:term)
                 (args:(term)list) /\
                 (x':num->bool) = (FVT:term->num->bool) (x:term)) [9]
          by MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "FVT(V x)")),5,8;
      qed by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [term_DISTINCT]),5,9;
    qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),4;
    !(v:num).
        (MEM:term->(term)list->bool) ((V:num->term) (v:num))
        (args:(term)list)
        ==> (?(x:num->bool).
                 (v:num) IN (x:num->bool) /\
                 (?(x':term).
                      (MEM:term->(term)list->bool) (x':term)
                      (args:(term)list) /\
                      (x:num->bool) = (FVT:term->num->bool) (x':term))) /\
            ~((Fn:num->(term)list->term) (f:num) (args:(term)list) =
              (V:num->term) (v:num)) [10]
      by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "x:num")),3;
    !(v:num).
        (MEM:term->(term)list->bool) ((V:num->term) (v:num))
        (args:(term)list)
        ==> (v:num) IN
            (FVT:term->num->bool)
            ((Fn:num->(term)list->term) (f:num) (args:(term)list)) /\
            ~((Fn:num->(term)list->term) (f:num) (args:(term)list) =
              (V:num->term) (v:num)) [11]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FVT; IN_LIST_UNION; GSYM EX_MEM; GSYM ALL_MEM; MEM_MAP]),10;
    !(s:num) (l:(term)list).
        (ALL:(term->bool)->(term)list->bool)
        (\(a:term).
             (MEM:term->(term)list->bool) (a:term) (args:(term)list)
             ==> (a:term) <<
                 (Fn:num->(term)list->term) (f:num) (args:(term)list))
        (l:(term)list)
        ==> (MEM:term->(term)list->bool)
            ((Fn:num->(term)list->term) (s:num) (l:(term)list))
            (args:(term)list)
        ==> (?(gi:term).
                 (MEM:term->(term)list->bool) (gi:term)
                 (args:(term)list) /\
                 ((Fn:num->(term)list->term) (s:num) (l:(term)list) <<
                  (gi:term) \/
                  (Fn:num->(term)list->term) (s:num) (l:(term)list) =
                  (gi:term))) \/
            (!(fi:term).
                 (MEM:term->(term)list->bool) (fi:term) (l:(term)list)
                 ==> (fi:term) <<
                     (Fn:num->(term)list->term) (f:num)
                     (args:(term)list)) /\
            (((s:num) < (f:num) \/
              (s:num) = (f:num) /\
              (LENGTH:(term)list->num) (l:(term)list) <
              (LENGTH:(term)list->num) (args:(term)list)) \/
             (s:num) = (f:num) /\
             (LEX:(term->term->bool)->(term)list->(term)list->bool)
             ((<<):term->term->bool)
             (l:(term)list)
             (args:(term)list)) [12] from MESON_TAC [];
    (!(v:num).
         (MEM:term->(term)list->bool) ((V:num->term) (v:num))
         (args:(term)list)
         ==> (v:num) IN
             (FVT:term->num->bool)
             ((Fn:num->(term)list->term) (f:num) (args:(term)list)) /\
             ~((Fn:num->(term)list->term) (f:num) (args:(term)list) =
               (V:num->term) (v:num))) /\
    (!(s:num) (l:(term)list).
         (ALL:(term->bool)->(term)list->bool)
         (\(a:term).
              (MEM:term->(term)list->bool) (a:term) (args:(term)list)
              ==> (a:term) <<
                  (Fn:num->(term)list->term) (f:num) (args:(term)list))
         (l:(term)list)
         ==> (MEM:term->(term)list->bool)
             ((Fn:num->(term)list->term) (s:num) (l:(term)list))
             (args:(term)list)
         ==> (?(gi:term).
                  (MEM:term->(term)list->bool) (gi:term)
                  (args:(term)list) /\
                  ((Fn:num->(term)list->term) (s:num) (l:(term)list) <<
                   (gi:term) \/
                   (Fn:num->(term)list->term) (s:num) (l:(term)list) =
                   (gi:term))) \/
             (!(fi:term).
                  (MEM:term->(term)list->bool) (fi:term) (l:(term)list)
                  ==> (fi:term) <<
                      (Fn:num->(term)list->term) (f:num)
                      (args:(term)list)) /\
             (((s:num) < (f:num) \/
               (s:num) = (f:num) /\
               (LENGTH:(term)list->num) (l:(term)list) <
               (LENGTH:(term)list->num) (args:(term)list)) \/
              (s:num) = (f:num) /\
              (LEX:(term->term->bool)->(term)list->(term)list->bool)
              ((<<):term->term->bool)
              (l:(term)list)
              (args:(term)list))) [13]
      by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),11,12;
    (!(v:num).
         (MEM:term->(term)list->bool) ((V:num->term) (v:num))
         (args:(term)list)
         ==> (V:num->term) (v:num) <<
             (Fn:num->(term)list->term) (f:num) (args:(term)list)) /\
    (!(s:num) (l:(term)list).
         (ALL:(term->bool)->(term)list->bool)
         (\(a:term).
              (MEM:term->(term)list->bool) (a:term) (args:(term)list)
              ==> (a:term) <<
                  (Fn:num->(term)list->term) (f:num) (args:(term)list))
         (l:(term)list)
         ==> (MEM:term->(term)list->bool)
             ((Fn:num->(term)list->term) (s:num) (l:(term)list))
             (args:(term)list)
         ==> (Fn:num->(term)list->term) (s:num) (l:(term)list) <<
             (Fn:num->(term)list->term) (f:num) (args:(term)list)) [14]
      by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [LPO_CASES]),13;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),14;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_TAC),2;
|miz}));;

let LPO_SUBTERM = Miz3_inline.prove
 (`!s t. s subterm t ==> (s = t) \/ s << t`,
  ("@binding:Logic/lpo.ml:565:4:LPO_SUBTERM:0", {miz|!(s:term) (t:term).
    (s:term) subterm (t:term)
    ==> (s:term) = (t:term) \/ (s:term) << (t:term) [1]
proof
  !(a:term) (s:term) (f:num) (args:(term)list).
      (MEM:term->(term)list->bool) (a:term) (args:(term)list)
      ==> (s:term) = (a:term)
      ==> (s:term) =
          (Fn:num->(term)list->term) (f:num) (args:(term)list) \/
          (s:term) <<
          (Fn:num->(term)list->term) (f:num) (args:(term)list) [2]
  proof
    let a s be term;
    let f be num;
    let args be (term)list;
    assume (MEM:term->(term)list->bool) (a:term) (args:(term)list) [3];
    assume (s:term) = (a:term) [4];
  qed
    by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [LPO_SUBTERM_LEMMA]),4,3;
  !(a:term) (s:term) (f:num) (args:(term)list).
      (MEM:term->(term)list->bool) (a:term) (args:(term)list)
      ==> (s:term) << (a:term)
      ==> (s:term) =
          (Fn:num->(term)list->term) (f:num) (args:(term)list) \/
          (s:term) <<
          (Fn:num->(term)list->term) (f:num) (args:(term)list) [5]
  proof
    let a s be term;
    let f be num;
    let args be (term)list;
    assume (MEM:term->(term)list->bool) (a:term) (args:(term)list) [6];
    assume (s:term) << (a:term) [7];
    (s:term) << (a:term) /\
    (a:term) << (Fn:num->(term)list->term) (f:num) (args:(term)list) [8]
      by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [LPO_SUBTERM_LEMMA]),7,6;
    ?(t:term).
        (s:term) << (t:term) /\
        (t:term) <<
        (Fn:num->(term)list->term) (f:num) (args:(term)list) [9]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "a:term")),7,6,8;
    (s:term) << (Fn:num->(term)list->term) (f:num) (args:(term)list) [10]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LPO_TRANS),7,6,9;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISJ2_TAC),7,6,10;
  !(s:term) (a:term) (f:num) (args:(term)list).
      ((s:term) = (a:term) \/ (s:term) << (a:term)) /\
      (MEM:term->(term)list->bool) (a:term) (args:(term)list)
      ==> (s:term) =
          (Fn:num->(term)list->term) (f:num) (args:(term)list) \/
          (s:term) <<
          (Fn:num->(term)list->term) (f:num) (args:(term)list) [11]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,5;
  (!(t:term). (t:term) = (t:term) \/ (t:term) << (t:term)) /\
  (!(s:term) (a:term) (f:num) (args:(term)list).
       ((s:term) = (a:term) \/ (s:term) << (a:term)) /\
       (MEM:term->(term)list->bool) (a:term) (args:(term)list)
       ==> (s:term) =
           (Fn:num->(term)list->term) (f:num) (args:(term)list) \/
           (s:term) <<
           (Fn:num->(term)list->term) (f:num) (args:(term)list)) [12]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC []),11;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC subterm_INDUCT),12;
|miz}));;

let LPO_PSUBTERM = Miz3_inline.prove
 (`!s t. s psubterm t ==> s << t`,
  ("@binding:Logic/lpo.ml:572:4:LPO_PSUBTERM:0", {miz|!(s:term) (t:term). (s:term) psubterm (t:term) ==> (s:term) << (t:term) [1]
proof
  !(s:term) (t:term).
      (s:term) subterm (t:term) /\ ~((s:term) = (t:term))
      ==> (s:term) << (t:term) [2] by MESON_TAC [LPO_SUBTERM];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [psubterm]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* LPO is compatible with instantiation.                                     *)
(* ------------------------------------------------------------------------- *)

let LPO_INSTANTIATION = Miz3_inline.prove
 (`!i s t. s << t ==> termsubst i s << termsubst i t`,
  ("@binding:Logic/lpo.ml:580:4:LPO_INSTANTIATION:0", {miz|!(i:num->term) (s:term) (t:term).
    (s:term) << (t:term)
    ==> (termsubst:(num->term)->term->term) (i:num->term) (s:term) <<
        (termsubst:(num->term)->term->term) (i:num->term) (t:term) [1]
proof
  let i be num->term;
  !(x:num) (s:term).
      (x:num) IN (FVT:term->num->bool) (s:term) /\
      ~((s:term) = (V:num->term) (x:num))
      ==> (termsubst:(num->term)->term->term) (i:num->term)
          ((V:num->term) (x:num)) <<
          (termsubst:(num->term)->term->term) (i:num->term) (s:term) [2]
  proof
    let x be num;
    let s be term;
    ~((s:term) = (V:num->term) (x:num))
    ==> (x:num) IN (FVT:term->num->bool) (s:term)
    ==> (termsubst:(num->term)->term->term) (i:num->term)
        ((V:num->term) (x:num)) <<
        (termsubst:(num->term)->term->term) (i:num->term) (s:term) [3]
    proof
      assume ~((s:term) = (V:num->term) (x:num)) [4];
      assume (x:num) IN (FVT:term->num->bool) (s:term) [5];
      (V:num->term) (x:num) subterm (s:term) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [SUBTERM_FVT]),5,4;
      (V:num->term) (x:num) psubterm (s:term) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [psubterm]),5,4,6;
      (termsubst:(num->term)->term->term) (i:num->term)
      ((V:num->term) (x:num)) psubterm
      (termsubst:(num->term)->term->term) (i:num->term) (s:term) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC PSUBTERM_INSTANTIATION),5,4,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC LPO_PSUBTERM),5,4,8;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)),3;
  !(si:term) (ft:num) (fs:num) (targs:(term)list) (sargs:(term)list).
      (MEM:term->(term)list->bool) (si:term) (sargs:(term)list) /\
      ((termsubst:(num->term)->term->term) (i:num->term)
       ((Fn:num->(term)list->term) (ft:num) (targs:(term)list)) <<
       (termsubst:(num->term)->term->term) (i:num->term) (si:term) \/
       (si:term) =
       (Fn:num->(term)list->term) (ft:num) (targs:(term)list))
      ==> (termsubst:(num->term)->term->term) (i:num->term)
          ((Fn:num->(term)list->term) (ft:num) (targs:(term)list)) <<
          (termsubst:(num->term)->term->term) (i:num->term)
          ((Fn:num->(term)list->term) (fs:num) (sargs:(term)list)) [9]
  proof
    let si be term;
    let ft fs be num;
    let targs sargs be (term)list;
    (termsubst:(num->term)->term->term) (i:num->term)
    ((Fn:num->(term)list->term) (ft:num) (targs:(term)list)) <<
    (termsubst:(num->term)->term->term) (i:num->term) (si:term) \/
    (si:term) = (Fn:num->(term)list->term) (ft:num) (targs:(term)list)
    ==> (MEM:term->(term)list->bool) (si:term) (sargs:(term)list)
    ==> (termsubst:(num->term)->term->term) (i:num->term)
        ((Fn:num->(term)list->term) (ft:num) (targs:(term)list)) <<
        (termsubst:(num->term)->term->term) (i:num->term)
        ((Fn:num->(term)list->term) (fs:num) (sargs:(term)list)) [10]
    proof
      assume (termsubst:(num->term)->term->term) (i:num->term)
             ((Fn:num->(term)list->term) (ft:num) (targs:(term)list)) <<
             (termsubst:(num->term)->term->term) (i:num->term)
             (si:term) \/
             (si:term) =
             (Fn:num->(term)list->term) (ft:num) (targs:(term)list) [11];
      assume (MEM:term->(term)list->bool) (si:term) (sargs:(term)list) [12];
      ?(si:term).
          (?(x:term).
               (MEM:term->(term)list->bool) (x:term) (sargs:(term)list) /\
               (si:term) =
               (termsubst:(num->term)->term->term) (i:num->term)
               (x:term)) /\
          ((Fn:num->(term)list->term) (ft:num)
           ((MAP:(term->term)->(term)list->(term)list)
            ((termsubst:(num->term)->term->term) (i:num->term))
           (targs:(term)list)) <<
           (si:term) \/
           (si:term) =
           (Fn:num->(term)list->term) (ft:num)
           ((MAP:(term->term)->(term)list->(term)list)
            ((termsubst:(num->term)->term->term) (i:num->term))
           (targs:(term)list))) [13]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [termsubst]),12,11;
      ?(si:term).
          (MEM:term->(term)list->bool) (si:term)
          ((MAP:(term->term)->(term)list->(term)list)
           ((termsubst:(num->term)->term->term) (i:num->term))
          (sargs:(term)list)) /\
          ((Fn:num->(term)list->term) (ft:num)
           ((MAP:(term->term)->(term)list->(term)list)
            ((termsubst:(num->term)->term->term) (i:num->term))
           (targs:(term)list)) <<
           (si:term) \/
           (si:term) =
           (Fn:num->(term)list->term) (ft:num)
           ((MAP:(term->term)->(term)list->(term)list)
            ((termsubst:(num->term)->term->term) (i:num->term))
           (targs:(term)list))) [14]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [MEM_MAP]),12,11,13;
      (Fn:num->(term)list->term) (ft:num)
      ((MAP:(term->term)->(term)list->(term)list)
       ((termsubst:(num->term)->term->term) (i:num->term))
      (targs:(term)list)) <<
      (Fn:num->(term)list->term) (fs:num)
      ((MAP:(term->term)->(term)list->(term)list)
       ((termsubst:(num->term)->term->term) (i:num->term))
      (sargs:(term)list)) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (el 1 (CONJUNCTS lpo_RULES))),12,11,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [termsubst]),12,11,15;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)),10;
  !(fs:num) (sargs:(term)list) (ft:num) (targs:(term)list) 
      (si:term).
      (MEM:term->(term)list->bool) (si:term) (sargs:(term)list) /\
      ((termsubst:(num->term)->term->term) (i:num->term)
       ((Fn:num->(term)list->term) (ft:num) (targs:(term)list)) <<
       (termsubst:(num->term)->term->term) (i:num->term) (si:term) \/
       (si:term) =
       (Fn:num->(term)list->term) (ft:num) (targs:(term)list))
      ==> (termsubst:(num->term)->term->term) (i:num->term)
          ((Fn:num->(term)list->term) (ft:num) (targs:(term)list)) <<
          (termsubst:(num->term)->term->term) (i:num->term)
          ((Fn:num->(term)list->term) (fs:num) (sargs:(term)list)) [16]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),9;
  !(ft:num) (fs:num) (targs:(term)list) (sargs:(term)list).
      ((fs:num) > (ft:num) \/
       (fs:num) = (ft:num) /\
       (LENGTH:(term)list->num) (sargs:(term)list) >
       (LENGTH:(term)list->num) (targs:(term)list)) /\
      (ALL:(term->bool)->(term)list->bool)
      (\(ti:term).
           (termsubst:(num->term)->term->term) (i:num->term) (ti:term) <<
           (termsubst:(num->term)->term->term) (i:num->term)
           ((Fn:num->(term)list->term) (fs:num) (sargs:(term)list)))
      (targs:(term)list)
      ==> (termsubst:(num->term)->term->term) (i:num->term)
          ((Fn:num->(term)list->term) (ft:num) (targs:(term)list)) <<
          (termsubst:(num->term)->term->term) (i:num->term)
          ((Fn:num->(term)list->term) (fs:num) (sargs:(term)list)) [17]
  proof
    let ft fs be num;
    let targs sargs be (term)list;
    (ALL:(term->bool)->(term)list->bool)
    (\(ti:term).
         (termsubst:(num->term)->term->term) (i:num->term) (ti:term) <<
         (termsubst:(num->term)->term->term) (i:num->term)
         ((Fn:num->(term)list->term) (fs:num) (sargs:(term)list)))
    (targs:(term)list)
    ==> (fs:num) > (ft:num) \/
        (fs:num) = (ft:num) /\
        (LENGTH:(term)list->num) (sargs:(term)list) >
        (LENGTH:(term)list->num) (targs:(term)list)
    ==> (termsubst:(num->term)->term->term) (i:num->term)
        ((Fn:num->(term)list->term) (ft:num) (targs:(term)list)) <<
        (termsubst:(num->term)->term->term) (i:num->term)
        ((Fn:num->(term)list->term) (fs:num) (sargs:(term)list)) [18]
    proof
      assume (ALL:(term->bool)->(term)list->bool)
             (\(ti:term).
                  (termsubst:(num->term)->term->term) (i:num->term)
                  (ti:term) <<
                  (termsubst:(num->term)->term->term) (i:num->term)
                  ((Fn:num->(term)list->term) (fs:num)
                  (sargs:(term)list)))
             (targs:(term)list) [19];
      assume (fs:num) > (ft:num) \/
             (fs:num) = (ft:num) /\
             (LENGTH:(term)list->num) (sargs:(term)list) >
             (LENGTH:(term)list->num) (targs:(term)list) [20];
      (!(x:term).
           (MEM:term->(term)list->bool) (x:term) (targs:(term)list)
           ==> (termsubst:(num->term)->term->term) (i:num->term)
               (x:term) <<
               (Fn:num->(term)list->term) (fs:num)
               ((MAP:(term->term)->(term)list->(term)list)
                ((termsubst:(num->term)->term->term) (i:num->term))
               (sargs:(term)list)))
      ==> ((fs:num) > (ft:num) \/
           (fs:num) = (ft:num) /\
           (LENGTH:(term)list->num) (sargs:(term)list) >
           (LENGTH:(term)list->num) (targs:(term)list)) /\
          (!(x:term).
               (?(x':term).
                    (MEM:term->(term)list->bool) (x':term)
                    (targs:(term)list) /\
                    (x:term) =
                    (termsubst:(num->term)->term->term) (i:num->term)
                    (x':term))
               ==> (x:term) <<
                   (Fn:num->(term)list->term) (fs:num)
                   ((MAP:(term->term)->(term)list->(term)list)
                    ((termsubst:(num->term)->term->term) (i:num->term))
                   (sargs:(term)list))) [21]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),20;
      (!(x:term).
           (MEM:term->(term)list->bool) (x:term) (targs:(term)list)
           ==> (\(ti:term).
                    (termsubst:(num->term)->term->term) (i:num->term)
                    (ti:term) <<
                    (termsubst:(num->term)->term->term) (i:num->term)
                    ((Fn:num->(term)list->term) (fs:num)
                    (sargs:(term)list)))
               (x:term))
      ==> ((fs:num) > (ft:num) \/
           (fs:num) = (ft:num) /\
           (LENGTH:(term)list->num)
           ((MAP:(term->term)->(term)list->(term)list)
            ((termsubst:(num->term)->term->term) (i:num->term))
           (sargs:(term)list)) >
           (LENGTH:(term)list->num)
           ((MAP:(term->term)->(term)list->(term)list)
            ((termsubst:(num->term)->term->term) (i:num->term))
           (targs:(term)list))) /\
          (ALL:(term->bool)->(term)list->bool)
          (\(ti:term).
               (ti:term) <<
               (Fn:num->(term)list->term) (fs:num)
               ((MAP:(term->term)->(term)list->(term)list)
                ((termsubst:(num->term)->term->term) (i:num->term))
               (sargs:(term)list)))
          ((MAP:(term->term)->(term)list->(term)list)
           ((termsubst:(num->term)->term->term) (i:num->term))
          (targs:(term)list)) [22]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM ALL_MEM; MEM_MAP; termsubst; LENGTH_MAP])),20,21;
      ((fs:num) > (ft:num) \/
       (fs:num) = (ft:num) /\
       (LENGTH:(term)list->num)
       ((MAP:(term->term)->(term)list->(term)list)
        ((termsubst:(num->term)->term->term) (i:num->term))
       (sargs:(term)list)) >
       (LENGTH:(term)list->num)
       ((MAP:(term->term)->(term)list->(term)list)
        ((termsubst:(num->term)->term->term) (i:num->term))
       (targs:(term)list))) /\
      (ALL:(term->bool)->(term)list->bool)
      (\(ti:term).
           (ti:term) <<
           (Fn:num->(term)list->term) (fs:num)
           ((MAP:(term->term)->(term)list->(term)list)
            ((termsubst:(num->term)->term->term) (i:num->term))
           (sargs:(term)list)))
      ((MAP:(term->term)->(term)list->(term)list)
       ((termsubst:(num->term)->term->term) (i:num->term))
      (targs:(term)list)) [23]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [GSYM ALL_MEM]))),20,19,22;
      (Fn:num->(term)list->term) (ft:num)
      ((MAP:(term->term)->(term)list->(term)list)
       ((termsubst:(num->term)->term->term) (i:num->term))
      (targs:(term)list)) <<
      (Fn:num->(term)list->term) (fs:num)
      ((MAP:(term->term)->(term)list->(term)list)
       ((termsubst:(num->term)->term->term) (i:num->term))
      (sargs:(term)list)) [24]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (el 2 (CONJUNCTS lpo_RULES))),20,19,23;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [termsubst]),20,19,24;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)),18;
  !(fs:num) (ft:num) (sargs:(term)list) (targs:(term)list).
      ((fs:num) > (ft:num) \/
       (fs:num) = (ft:num) /\
       (LENGTH:(term)list->num) (sargs:(term)list) >
       (LENGTH:(term)list->num) (targs:(term)list)) /\
      (ALL:(term->bool)->(term)list->bool)
      (\(ti:term).
           (termsubst:(num->term)->term->term) (i:num->term) (ti:term) <<
           (termsubst:(num->term)->term->term) (i:num->term)
           ((Fn:num->(term)list->term) (fs:num) (sargs:(term)list)))
      (targs:(term)list)
      ==> (termsubst:(num->term)->term->term) (i:num->term)
          ((Fn:num->(term)list->term) (ft:num) (targs:(term)list)) <<
          (termsubst:(num->term)->term->term) (i:num->term)
          ((Fn:num->(term)list->term) (fs:num) (sargs:(term)list)) [25]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),17;
  !(targs:(term)list) (sargs:(term)list) (f:num).
      (ALL:(term->bool)->(term)list->bool)
      (\(ti:term).
           (termsubst:(num->term)->term->term) (i:num->term) (ti:term) <<
           (termsubst:(num->term)->term->term) (i:num->term)
           ((Fn:num->(term)list->term) (f:num) (sargs:(term)list)))
      (targs:(term)list) /\
      (LEX:(term->term->bool)->(term)list->(term)list->bool)
      (\(s:term) (t:term).
           (termsubst:(num->term)->term->term) (i:num->term) (s:term) <<
           (termsubst:(num->term)->term->term) (i:num->term) (t:term))
      (targs:(term)list)
      (sargs:(term)list)
      ==> (termsubst:(num->term)->term->term) (i:num->term)
          ((Fn:num->(term)list->term) (f:num) (targs:(term)list)) <<
          (termsubst:(num->term)->term->term) (i:num->term)
          ((Fn:num->(term)list->term) (f:num) (sargs:(term)list)) [26]
  proof
    let targs sargs be (term)list;
    let f be num;
    (LEX:(term->term->bool)->(term)list->(term)list->bool)
    (\(s:term) (t:term).
         (termsubst:(num->term)->term->term) (i:num->term) (s:term) <<
         (termsubst:(num->term)->term->term) (i:num->term) (t:term))
    (targs:(term)list)
    (sargs:(term)list)
    ==> (ALL:(term->bool)->(term)list->bool)
        (\(ti:term).
             (termsubst:(num->term)->term->term) (i:num->term)
             (ti:term) <<
             (termsubst:(num->term)->term->term) (i:num->term)
             ((Fn:num->(term)list->term) (f:num) (sargs:(term)list)))
        (targs:(term)list)
    ==> (termsubst:(num->term)->term->term) (i:num->term)
        ((Fn:num->(term)list->term) (f:num) (targs:(term)list)) <<
        (termsubst:(num->term)->term->term) (i:num->term)
        ((Fn:num->(term)list->term) (f:num) (sargs:(term)list)) [27]
    proof
      assume (LEX:(term->term->bool)->(term)list->(term)list->bool)
             (\(s:term) (t:term).
                  (termsubst:(num->term)->term->term) (i:num->term)
                  (s:term) <<
                  (termsubst:(num->term)->term->term) (i:num->term)
                  (t:term))
             (targs:(term)list)
             (sargs:(term)list) [28];
      assume (ALL:(term->bool)->(term)list->bool)
             (\(ti:term).
                  (termsubst:(num->term)->term->term) (i:num->term)
                  (ti:term) <<
                  (termsubst:(num->term)->term->term) (i:num->term)
                  ((Fn:num->(term)list->term) (f:num)
                  (sargs:(term)list)))
             (targs:(term)list) [29];
      (LEX:(term->term->bool)->(term)list->(term)list->bool)
      (\(s:term) (t:term).
           (termsubst:(num->term)->term->term) (i:num->term) (s:term) <<
           (termsubst:(num->term)->term->term) (i:num->term) (t:term))
      (targs:(term)list)
      (sargs:(term)list)
      ==> (ALL:(term->bool)->(term)list->bool)
          (\(ti:term).
               (termsubst:(num->term)->term->term) (i:num->term)
               (ti:term) <<
               (Fn:num->(term)list->term) (f:num)
               ((MAP:(term->term)->(term)list->(term)list)
                ((termsubst:(num->term)->term->term) (i:num->term))
               (sargs:(term)list)))
          (targs:(term)list)
      ==> (ALL:(term->bool)->(term)list->bool)
          (\(x:term).
               (termsubst:(num->term)->term->term) (i:num->term)
               (x:term) <<
               (Fn:num->(term)list->term) (f:num)
               ((MAP:(term->term)->(term)list->(term)list)
                ((termsubst:(num->term)->term->term) (i:num->term))
               (sargs:(term)list)))
          (targs:(term)list) /\
          (LEX:(term->term->bool)->(term)list->(term)list->bool)
          ((<<):term->term->bool)
          ((MAP:(term->term)->(term)list->(term)list)
           ((termsubst:(num->term)->term->term) (i:num->term))
          (targs:(term)list))
          ((MAP:(term->term)->(term)list->(term)list)
           ((termsubst:(num->term)->term->term) (i:num->term))
          (sargs:(term)list)) [30]
      proof
        assume (LEX:(term->term->bool)->(term)list->(term)list->bool)
               (\(s:term) (t:term).
                    (termsubst:(num->term)->term->term) (i:num->term)
                    (s:term) <<
                    (termsubst:(num->term)->term->term) (i:num->term)
                    (t:term))
               (targs:(term)list)
               (sargs:(term)list) [31];
        assume (ALL:(term->bool)->(term)list->bool)
               (\(ti:term).
                    (termsubst:(num->term)->term->term) (i:num->term)
                    (ti:term) <<
                    (Fn:num->(term)list->term) (f:num)
                    ((MAP:(term->term)->(term)list->(term)list)
                     ((termsubst:(num->term)->term->term)
                     (i:num->term))
                    (sargs:(term)list)))
               (targs:(term)list) [32];
      qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_SIMP_TAC [LEX_MAP]),32,31;
      (ALL:(term->bool)->(term)list->bool)
      (\(x:term).
           (termsubst:(num->term)->term->term) (i:num->term) (x:term) <<
           (Fn:num->(term)list->term) (f:num)
           ((MAP:(term->term)->(term)list->(term)list)
            ((termsubst:(num->term)->term->term) (i:num->term))
           (sargs:(term)list)))
      (targs:(term)list) /\
      (LEX:(term->term->bool)->(term)list->(term)list->bool)
      ((<<):term->term->bool)
      ((MAP:(term->term)->(term)list->(term)list)
       ((termsubst:(num->term)->term->term) (i:num->term))
      (targs:(term)list))
      ((MAP:(term->term)->(term)list->(term)list)
       ((termsubst:(num->term)->term->term) (i:num->term))
      (sargs:(term)list)) [33]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [termsubst])),29,28,30;
      (ALL:(term->bool)->(term)list->bool)
      (\(ti:term).
           (ti:term) <<
           (Fn:num->(term)list->term) (f:num)
           ((MAP:(term->term)->(term)list->(term)list)
            ((termsubst:(num->term)->term->term) (i:num->term))
           (sargs:(term)list)))
      ((MAP:(term->term)->(term)list->(term)list)
       ((termsubst:(num->term)->term->term) (i:num->term))
      (targs:(term)list)) /\
      (LEX:(term->term->bool)->(term)list->(term)list->bool)
      ((<<):term->term->bool)
      ((MAP:(term->term)->(term)list->(term)list)
       ((termsubst:(num->term)->term->term) (i:num->term))
      (targs:(term)list))
      ((MAP:(term->term)->(term)list->(term)list)
       ((termsubst:(num->term)->term->term) (i:num->term))
      (sargs:(term)list)) [34]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ALL_MAP; o_DEF]),29,28,33;
      (Fn:num->(term)list->term) (f:num)
      ((MAP:(term->term)->(term)list->(term)list)
       ((termsubst:(num->term)->term->term) (i:num->term))
      (targs:(term)list)) <<
      (Fn:num->(term)list->term) (f:num)
      ((MAP:(term->term)->(term)list->(term)list)
       ((termsubst:(num->term)->term->term) (i:num->term))
      (sargs:(term)list)) [35]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC (el 3 (CONJUNCTS lpo_RULES))),29,28,34;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [termsubst]),29,28,35;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)),27;
  !(f:num) (sargs:(term)list) (targs:(term)list).
      (ALL:(term->bool)->(term)list->bool)
      (\(ti:term).
           (termsubst:(num->term)->term->term) (i:num->term) (ti:term) <<
           (termsubst:(num->term)->term->term) (i:num->term)
           ((Fn:num->(term)list->term) (f:num) (sargs:(term)list)))
      (targs:(term)list) /\
      (LEX:(term->term->bool)->(term)list->(term)list->bool)
      (\(s:term) (t:term).
           (termsubst:(num->term)->term->term) (i:num->term) (s:term) <<
           (termsubst:(num->term)->term->term) (i:num->term) (t:term))
      (targs:(term)list)
      (sargs:(term)list)
      ==> (termsubst:(num->term)->term->term) (i:num->term)
          ((Fn:num->(term)list->term) (f:num) (targs:(term)list)) <<
          (termsubst:(num->term)->term->term) (i:num->term)
          ((Fn:num->(term)list->term) (f:num) (sargs:(term)list)) [36]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),26;
  (!(x:num) (s:term).
       (x:num) IN (FVT:term->num->bool) (s:term) /\
       ~((s:term) = (V:num->term) (x:num))
       ==> (termsubst:(num->term)->term->term) (i:num->term)
           ((V:num->term) (x:num)) <<
           (termsubst:(num->term)->term->term) (i:num->term) (s:term)) /\
  (!(fs:num) (sargs:(term)list) (ft:num) (targs:(term)list) 
       (si:term).
       (MEM:term->(term)list->bool) (si:term) (sargs:(term)list) /\
       ((termsubst:(num->term)->term->term) (i:num->term)
        ((Fn:num->(term)list->term) (ft:num) (targs:(term)list)) <<
        (termsubst:(num->term)->term->term) (i:num->term) (si:term) \/
        (si:term) =
        (Fn:num->(term)list->term) (ft:num) (targs:(term)list))
       ==> (termsubst:(num->term)->term->term) (i:num->term)
           ((Fn:num->(term)list->term) (ft:num) (targs:(term)list)) <<
           (termsubst:(num->term)->term->term) (i:num->term)
           ((Fn:num->(term)list->term) (fs:num) (sargs:(term)list))) /\
  (!(fs:num) (ft:num) (sargs:(term)list) (targs:(term)list).
       ((fs:num) > (ft:num) \/
        (fs:num) = (ft:num) /\
        (LENGTH:(term)list->num) (sargs:(term)list) >
        (LENGTH:(term)list->num) (targs:(term)list)) /\
       (ALL:(term->bool)->(term)list->bool)
       (\(ti:term).
            (termsubst:(num->term)->term->term) (i:num->term) (ti:term) <<
            (termsubst:(num->term)->term->term) (i:num->term)
            ((Fn:num->(term)list->term) (fs:num) (sargs:(term)list)))
       (targs:(term)list)
       ==> (termsubst:(num->term)->term->term) (i:num->term)
           ((Fn:num->(term)list->term) (ft:num) (targs:(term)list)) <<
           (termsubst:(num->term)->term->term) (i:num->term)
           ((Fn:num->(term)list->term) (fs:num) (sargs:(term)list))) /\
  (!(f:num) (sargs:(term)list) (targs:(term)list).
       (ALL:(term->bool)->(term)list->bool)
       (\(ti:term).
            (termsubst:(num->term)->term->term) (i:num->term) (ti:term) <<
            (termsubst:(num->term)->term->term) (i:num->term)
            ((Fn:num->(term)list->term) (f:num) (sargs:(term)list)))
       (targs:(term)list) /\
       (LEX:(term->term->bool)->(term)list->(term)list->bool)
       (\(s:term) (t:term).
            (termsubst:(num->term)->term->term) (i:num->term) (s:term) <<
            (termsubst:(num->term)->term->term) (i:num->term) (t:term))
       (targs:(term)list)
       (sargs:(term)list)
       ==> (termsubst:(num->term)->term->term) (i:num->term)
           ((Fn:num->(term)list->term) (f:num) (targs:(term)list)) <<
           (termsubst:(num->term)->term->term) (i:num->term)
           ((Fn:num->(term)list->term) (f:num) (sargs:(term)list))) [37]
    by MIZ3_HOL_BRANCHES [] 4 (REPEAT CONJ_TAC),2,16,25,36;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC lpo_INDUCT),37;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* LPO is a congruence.                                                      *)
(* ------------------------------------------------------------------------- *)

let LPO_CONGRUENCE = Miz3_inline.prove
 (`!s t. s << t
         ==> Fn f (APPEND largs (CONS s rargs))
              << Fn f (APPEND largs (CONS t rargs))`,
  ("@binding:Logic/lpo.ml:604:4:LPO_CONGRUENCE:0", {miz|parameter f be num;
parameter largs rargs be (term)list;
!(s:term) (t:term).
    (s:term) << (t:term)
    ==> (Fn:num->(term)list->term) (f:num)
        ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
        ((CONS:term->(term)list->(term)list) (s:term)
        (rargs:(term)list))) <<
        (Fn:num->(term)list->term) (f:num)
        ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
        ((CONS:term->(term)list->(term)list) (t:term)
        (rargs:(term)list))) [1]
proof
  let s t be term;
  assume (s:term) << (t:term) [2];
  !(u:term).
      (MEM:term->(term)list->bool) (u:term)
      ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
      ((CONS:term->(term)list->(term)list) (s:term) (rargs:(term)list)))
      ==> (u:term) <<
          (Fn:num->(term)list->term) (f:num)
          ((APPEND:(term)list->(term)list->(term)list)
           (largs:(term)list)
          ((CONS:term->(term)list->(term)list) (t:term)
          (rargs:(term)list))) [3]
  proof
    let u be term;
    (MEM:term->(term)list->bool) (u:term)
    ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
    ((CONS:term->(term)list->(term)list) (s:term) (rargs:(term)list)))
    ==> (u:term) <<
        (Fn:num->(term)list->term) (f:num)
        ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
        ((CONS:term->(term)list->(term)list) (t:term)
        (rargs:(term)list))) [4]
    proof
      assume (MEM:term->(term)list->bool) (u:term)
             ((APPEND:(term)list->(term)list->(term)list)
              (largs:(term)list)
             ((CONS:term->(term)list->(term)list) (s:term)
             (rargs:(term)list))) [5];
      (u:term) = (s:term)
      ==> (u:term) <<
          (Fn:num->(term)list->term) (f:num)
          ((APPEND:(term)list->(term)list->(term)list)
           (largs:(term)list)
          ((CONS:term->(term)list->(term)list) (t:term)
          (rargs:(term)list))) [6]
      proof
        assume (u:term) = (s:term) [7];
        (Fn:num->(term)list->term) (f:num)
        ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
        ((CONS:term->(term)list->(term)list) (t:term)
        (rargs:(term)list))) =
        (Fn:num->(term)list->term) (f:num)
        ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
        ((CONS:term->(term)list->(term)list) (t:term)
        (rargs:(term)list))) /\
        (MEM:term->(term)list->bool) (t:term)
        ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
        ((CONS:term->(term)list->(term)list) (t:term)
        (rargs:(term)list))) /\
        (t:term) subterm (t:term) [8]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [MEM; SUBTERM_REFL; MEM_APPEND]),2,5,7;
        ?(f':num) (args:(term)list) (u:term).
            (Fn:num->(term)list->term) (f:num)
            ((APPEND:(term)list->(term)list->(term)list)
             (largs:(term)list)
            ((CONS:term->(term)list->(term)list) (t:term)
            (rargs:(term)list))) =
            (Fn:num->(term)list->term) (f':num) (args:(term)list) /\
            (MEM:term->(term)list->bool) (u:term) (args:(term)list) /\
            (t:term) subterm (u:term) [9] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "f:num";
  parse_term "APPEND largs (CONS (t:term) rargs)";
  parse_term "t:term"]),2,5,7,8;
        (t:term) psubterm
        (Fn:num->(term)list->term) (f:num)
        ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
        ((CONS:term->(term)list->(term)list) (t:term)
        (rargs:(term)list))) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [PSUBTERM_CASES]),2,5,7,9;
        (t:term) <<
        (Fn:num->(term)list->term) (f:num)
        ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
        ((CONS:term->(term)list->(term)list) (t:term)
        (rargs:(term)list))) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LPO_PSUBTERM),2,5,7,10;
        (u:term) << (t:term) /\
        (t:term) <<
        (Fn:num->(term)list->term) (f:num)
        ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
        ((CONS:term->(term)list->(term)list) (t:term)
        (rargs:(term)list))) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),2,5,7,11;
        ?(t':term).
            (u:term) << (t':term) /\
            (t':term) <<
            (Fn:num->(term)list->term) (f:num)
            ((APPEND:(term)list->(term)list->(term)list)
             (largs:(term)list)
            ((CONS:term->(term)list->(term)list) (t:term)
            (rargs:(term)list))) [13]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "t:term")),2,5,7,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LPO_TRANS),2,5,7,13;
      ~((u:term) = (s:term))
      ==> (u:term) <<
          (Fn:num->(term)list->term) (f:num)
          ((APPEND:(term)list->(term)list->(term)list)
           (largs:(term)list)
          ((CONS:term->(term)list->(term)list) (t:term)
          (rargs:(term)list))) [14]
      proof
        assume ~((u:term) = (s:term)) [15];
        (MEM:term->(term)list->bool) (u:term)
        ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
        ((CONS:term->(term)list->(term)list) (t:term)
        (rargs:(term)list))) [16]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [MEM; MEM_APPEND]),2,5,15;
        (Fn:num->(term)list->term) (f:num)
        ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
        ((CONS:term->(term)list->(term)list) (t:term)
        (rargs:(term)list))) =
        (Fn:num->(term)list->term) (f:num)
        ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
        ((CONS:term->(term)list->(term)list) (t:term)
        (rargs:(term)list))) /\
        (MEM:term->(term)list->bool) (u:term)
        ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
        ((CONS:term->(term)list->(term)list) (t:term)
        (rargs:(term)list))) /\
        (u:term) subterm (u:term) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SUBTERM_REFL]),2,5,15,16;
        ?(f':num) (args:(term)list) (u':term).
            (Fn:num->(term)list->term) (f:num)
            ((APPEND:(term)list->(term)list->(term)list)
             (largs:(term)list)
            ((CONS:term->(term)list->(term)list) (t:term)
            (rargs:(term)list))) =
            (Fn:num->(term)list->term) (f':num) (args:(term)list) /\
            (MEM:term->(term)list->bool) (u':term) (args:(term)list) /\
            (u:term) subterm (u':term) [18] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "f:num";
  parse_term "APPEND largs (CONS (t:term) rargs)";
  parse_term "u:term"]),2,5,15,17;
        (u:term) psubterm
        (Fn:num->(term)list->term) (f:num)
        ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
        ((CONS:term->(term)list->(term)list) (t:term)
        (rargs:(term)list))) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [PSUBTERM_CASES]),2,5,15,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LPO_PSUBTERM),2,5,15,19;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 2 (ASM_CASES_TAC (parse_term "u:term = s")),2,5,6,14;
  qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),2,4;
  !(x:term).
      (MEM:term->(term)list->bool) (x:term)
      ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
      ((CONS:term->(term)list->(term)list) (s:term) (rargs:(term)list)))
      ==> (x:term) <<
          (Fn:num->(term)list->term) (f:num)
          ((APPEND:(term)list->(term)list->(term)list)
           (largs:(term)list)
          ((CONS:term->(term)list->(term)list) (t:term)
          (rargs:(term)list))) [20]
    by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "u:term")),2,3;
  (ALL:(term->bool)->(term)list->bool)
  (\(ti:term).
       (ti:term) <<
       (Fn:num->(term)list->term) (f:num)
       ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
       ((CONS:term->(term)list->(term)list) (t:term)
       (rargs:(term)list))))
  ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
  ((CONS:term->(term)list->(term)list) (s:term) (rargs:(term)list))) [21]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [GSYM ALL_MEM]),2,20;
  (LEX:(term->term->bool)->(term)list->(term)list->bool)
  ((<<):term->term->bool)
  ((APPEND:(term)list->(term)list->(term)list) []
  ((CONS:term->(term)list->(term)list) (s:term) (rargs:(term)list)))
  ((APPEND:(term)list->(term)list->(term)list) []
  ((CONS:term->(term)list->(term)list) (t:term) (rargs:(term)list))) [22]
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [LEX; APPEND]),2;
  !(h:term) (t':(term)list).
      (LEX:(term->term->bool)->(term)list->(term)list->bool)
      ((<<):term->term->bool)
      ((APPEND:(term)list->(term)list->(term)list) (t':(term)list)
      ((CONS:term->(term)list->(term)list) (s:term) (rargs:(term)list)))
      ((APPEND:(term)list->(term)list->(term)list) (t':(term)list)
      ((CONS:term->(term)list->(term)list) (t:term) (rargs:(term)list)))
      ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
          ((<<):term->term->bool)
          ((APPEND:(term)list->(term)list->(term)list)
           ((CONS:term->(term)list->(term)list) (h:term)
           (t':(term)list))
          ((CONS:term->(term)list->(term)list) (s:term)
          (rargs:(term)list)))
          ((APPEND:(term)list->(term)list->(term)list)
           ((CONS:term->(term)list->(term)list) (h:term)
           (t':(term)list))
          ((CONS:term->(term)list->(term)list) (t:term)
          (rargs:(term)list))) [23]
  proof
    let h be term;
    let t' be (term)list;
    assume (LEX:(term->term->bool)->(term)list->(term)list->bool)
           ((<<):term->term->bool)
           ((APPEND:(term)list->(term)list->(term)list) (t':(term)list)
           ((CONS:term->(term)list->(term)list) (s:term)
           (rargs:(term)list)))
           ((APPEND:(term)list->(term)list->(term)list) (t':(term)list)
           ((CONS:term->(term)list->(term)list) (t:term)
           (rargs:(term)list))) [24];
    (h:term) << (h:term)
    ==> (LENGTH:(term)list->num)
        ((APPEND:(term)list->(term)list->(term)list) (t':(term)list)
        ((CONS:term->(term)list->(term)list) (s:term)
        (rargs:(term)list))) =
        (LENGTH:(term)list->num)
        ((APPEND:(term)list->(term)list->(term)list) (t':(term)list)
        ((CONS:term->(term)list->(term)list) (t:term)
        (rargs:(term)list))) [25]
    proof
      assume (h:term) << (h:term) [26];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [LENGTH; LENGTH_APPEND]),2,24,26;
    if (h:term) << (h:term)
     then (LENGTH:(term)list->num)
         ((APPEND:(term)list->(term)list->(term)list) (t':(term)list)
         ((CONS:term->(term)list->(term)list) (s:term)
         (rargs:(term)list))) =
         (LENGTH:(term)list->num)
         ((APPEND:(term)list->(term)list->(term)list) (t':(term)list)
         ((CONS:term->(term)list->(term)list) (t:term)
         (rargs:(term)list)))
     else (T:bool) [27]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (COND_CASES_TAC),2,24,25;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [LEX; APPEND]),2,24,27;
  !(largs:(term)list).
      (LEX:(term->term->bool)->(term)list->(term)list->bool)
      ((<<):term->term->bool)
      ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
      ((CONS:term->(term)list->(term)list) (s:term) (rargs:(term)list)))
      ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
      ((CONS:term->(term)list->(term)list) (t:term) (rargs:(term)list))) [28]
    by MIZ3_HOL_BRANCHES [""] 2 (LIST_INDUCT_TAC),2,22,23;
  (LEX:(term->term->bool)->(term)list->(term)list->bool)
  ((<<):term->term->bool)
  ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
  ((CONS:term->(term)list->(term)list) (s:term) (rargs:(term)list)))
  ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
  ((CONS:term->(term)list->(term)list) (t:term) (rargs:(term)list))) [29]
    by MIZ3_HOL_BRANCHES [""] 1 (SPEC_TAC ((parse_term "largs:term list"), (parse_term "largs:term list"))),2,28;
  (ALL:(term->bool)->(term)list->bool)
  (\(ti:term).
       (ti:term) <<
       (Fn:num->(term)list->term) (f:num)
       ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
       ((CONS:term->(term)list->(term)list) (t:term)
       (rargs:(term)list))))
  ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
  ((CONS:term->(term)list->(term)list) (s:term) (rargs:(term)list))) /\
  (LEX:(term->term->bool)->(term)list->(term)list->bool)
  ((<<):term->term->bool)
  ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
  ((CONS:term->(term)list->(term)list) (s:term) (rargs:(term)list)))
  ((APPEND:(term)list->(term)list->(term)list) (largs:(term)list)
  ((CONS:term->(term)list->(term)list) (t:term) (rargs:(term)list))) [30]
    by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),2,21,29;
qed
  by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (last (CONJUNCTS lpo_RULES))),2,30;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* LPO is irreflexive.                                                       *)
(* ------------------------------------------------------------------------- *)

let LPO_REFL = Miz3_inline.prove
 (`!t. ~(t << t)`,
  ("@binding:Logic/lpo.ml:631:4:LPO_REFL:0", {miz|!(t:term). ~((t:term) << (t:term)) [1]
proof
  !(v:num). ~((V:num->term) (v:num) << (V:num->term) (v:num)) [2]
  proof
    let v be num;
    ~((v:num) IN (FVT:term->num->bool) ((V:num->term) (v:num)) /\
    ~((V:num->term) (v:num) = (V:num->term) (v:num))) [3]
      by REWRITE_TAC [];
  qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [LPO_CASES]),3;
  !(s:num) (l:(term)list).
      (ALL:(term->bool)->(term)list->bool)
      (\(t:term). ~((t:term) << (t:term)))
      (l:(term)list)
      ==> ~((Fn:num->(term)list->term) (s:num) (l:(term)list) <<
            (Fn:num->(term)list->term) (s:num) (l:(term)list)) [4]
  proof
    let s be num;
    let l be (term)list;
    (!(x:term).
       (MEM:term->(term)list->bool) (x:term) (l:(term)list)
       ==> ~((x:term) << (x:term)))
    ==> ~(?(gi:term).
            (MEM:term->(term)list->bool) (gi:term) (l:(term)list) /\
            ((Fn:num->(term)list->term) (s:num) (l:(term)list) <<
             (gi:term) \/
             (Fn:num->(term)list->term) (s:num) (l:(term)list) =
             (gi:term))) [5] from ASM_MESON_TAC
  [LPO_PSUBTERM;
  LPO_TRANS;
  PSUBTERM_CASES;
  SUBTERM_REFL;
  DESCENDANT_SMALLER;
  LT_REFL];
    (!(x:term).
         (MEM:term->(term)list->bool) (x:term) (l:(term)list)
         ==> ~((x:term) << (x:term)))
    ==> ~((?(gi:term).
               (MEM:term->(term)list->bool) (gi:term) (l:(term)list) /\
               ((Fn:num->(term)list->term) (s:num) (l:(term)list) <<
                (gi:term) \/
                (Fn:num->(term)list->term) (s:num) (l:(term)list) =
                (gi:term))) \/
          (!(fi:term).
               (MEM:term->(term)list->bool) (fi:term) (l:(term)list)
               ==> (fi:term) <<
                   (Fn:num->(term)list->term) (s:num) (l:(term)list)) /\
          (LEX:(term->term->bool)->(term)list->(term)list->bool)
          ((<<):term->term->bool)
          (l:(term)list)
          (l:(term)list)) [6]
      by MIZ3_HOL_BRANCHES [] 1 (ASM_SIMP_TAC [LEX_REFL]),5;
    (ALL:(term->bool)->(term)list->bool)
    (\(t:term). ~((t:term) << (t:term)))
    (l:(term)list)
    ==> ~((?(gi:term).
               (MEM:term->(term)list->bool) (gi:term) (l:(term)list) /\
               ((Fn:num->(term)list->term) (s:num) (l:(term)list) <<
                (gi:term) \/
                (Fn:num->(term)list->term) (s:num) (l:(term)list) =
                (gi:term))) \/
          (!(fi:term).
               (MEM:term->(term)list->bool) (fi:term) (l:(term)list)
               ==> (fi:term) <<
                   (Fn:num->(term)list->term) (s:num) (l:(term)list)) /\
          (((s:num) < (s:num) \/
            (LENGTH:(term)list->num) (l:(term)list) <
            (LENGTH:(term)list->num) (l:(term)list)) \/
           (LEX:(term->term->bool)->(term)list->(term)list->bool)
           ((<<):term->term->bool)
           (l:(term)list)
           (l:(term)list))) [7]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM ALL_MEM; LT_REFL]),6;
    (ALL:(term->bool)->(term)list->bool)
    (\(t:term). ~((t:term) << (t:term)))
    (l:(term)list)
    ==> ~((?(gi:term).
               (MEM:term->(term)list->bool) (gi:term) (l:(term)list) /\
               ((Fn:num->(term)list->term) (s:num) (l:(term)list) <<
                (gi:term) \/
                (Fn:num->(term)list->term) (s:num) (l:(term)list) =
                (gi:term))) \/
          (!(fi:term).
               (MEM:term->(term)list->bool) (fi:term) (l:(term)list)
               ==> (fi:term) <<
                   (Fn:num->(term)list->term) (s:num) (l:(term)list)) /\
          (((s:num) < (s:num) \/
            (s:num) = (s:num) /\
            (LENGTH:(term)list->num) (l:(term)list) <
            (LENGTH:(term)list->num) (l:(term)list)) \/
           (s:num) = (s:num) /\
           (LEX:(term->term->bool)->(term)list->(term)list->bool)
           ((<<):term->term->bool)
           (l:(term)list)
           (l:(term)list))) [8]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC []),7;
  qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [LPO_CASES]),8;
  (!(v:num). ~((V:num->term) (v:num) << (V:num->term) (v:num))) /\
  (!(s:num) (l:(term)list).
       (ALL:(term->bool)->(term)list->bool)
       (\(t:term). ~((t:term) << (t:term)))
       (l:(term)list)
       ==> ~((Fn:num->(term)list->term) (s:num) (l:(term)list) <<
             (Fn:num->(term)list->term) (s:num) (l:(term)list))) [9]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC term_INDUCT),9;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* LPO is wellfounded over a finite signature.                               *)
(* ------------------------------------------------------------------------- *)

let LPO_WF = Miz3_inline.prove
 (`!A. FINITE(A)
       ==> WF(\s t. functions_term(s) SUBSET A /\
                    functions_term(t) SUBSET A /\
                    s << t)`,
  ("@binding:Logic/lpo.ml:644:4:LPO_WF:0", {miz|!(A:num#num->bool).
    (FINITE:(num#num->bool)->bool) (A:num#num->bool)
    ==> (WF:(term->term->bool)->bool)
        (\(s:term) (t:term).
             (functions_term:term->num#num->bool) (s:term) SUBSET
             (A:num#num->bool) /\
             (functions_term:term->num#num->bool) (t:term) SUBSET
             (A:num#num->bool) /\
             (s:term) << (t:term)) [1]
proof
  let A be num#num->bool;
  (FINITE:(num#num->bool)->bool) (A:num#num->bool)
  ==> (WF:(term->term->bool)->bool)
      (\(s:term) (t:term).
           (functions_term:term->num#num->bool) (s:term) SUBSET
           (A:num#num->bool) /\
           (functions_term:term->num#num->bool) (t:term) SUBSET
           (A:num#num->bool) /\
           (s:term) << (t:term)) [2]
  proof
    assume (FINITE:(num#num->bool)->bool) (A:num#num->bool) [3];
    !(t:num->term).
        (!(n:num) (s:term).
             (NONWF:(term->term->bool)->term->bool)
             (\(s:term) (t:term).
                  (functions_term:term->num#num->bool) (s:term) SUBSET
                  (A:num#num->bool) /\
                  (functions_term:term->num#num->bool) (t:term) SUBSET
                  (A:num#num->bool) /\
                  (s:term) << (t:term))
             (s:term) /\
             (functions_term:term->num#num->bool) (s:term) SUBSET
             (A:num#num->bool) /\
             (functions_term:term->num#num->bool)
             ((t:num->term) (n:num)) SUBSET
             (A:num#num->bool) /\
             (s:term) << (t:num->term) (n:num)
             ==> (termsize:term->num)
                 ((t:num->term) ((SUC:num->num) (n:num))) <=
                 (termsize:term->num) (s:term))
        ==> (!(s:term).
                 (NONWF:(term->term->bool)->term->bool)
                 (\(s:term) (t:term).
                      (functions_term:term->num#num->bool) (s:term) SUBSET
                      (A:num#num->bool) /\
                      (functions_term:term->num#num->bool) (t:term) SUBSET
                      (A:num#num->bool) /\
                      (s:term) << (t:term))
                 (s:term)
                 ==> (termsize:term->num) ((t:num->term) 0) <=
                     (termsize:term->num) (s:term))
        ==> (!(n:num).
                 (functions_term:term->num#num->bool)
                 ((t:num->term) ((SUC:num->num) (n:num))) SUBSET
                 (A:num#num->bool) /\
                 (functions_term:term->num#num->bool)
                 ((t:num->term) (n:num)) SUBSET
                 (A:num#num->bool) /\
                 (t:num->term) ((SUC:num->num) (n:num)) <<
                 (t:num->term) (n:num))
        ==> (F:bool) [4]
    proof
      let t be num->term;
      assume !(n:num) (s:term).
                 (NONWF:(term->term->bool)->term->bool)
                 (\(s:term) (t:term).
                      (functions_term:term->num#num->bool) (s:term) SUBSET
                      (A:num#num->bool) /\
                      (functions_term:term->num#num->bool) (t:term) SUBSET
                      (A:num#num->bool) /\
                      (s:term) << (t:term))
                 (s:term) /\
                 (functions_term:term->num#num->bool) (s:term) SUBSET
                 (A:num#num->bool) /\
                 (functions_term:term->num#num->bool)
                 ((t:num->term) (n:num)) SUBSET
                 (A:num#num->bool) /\
                 (s:term) << (t:num->term) (n:num)
                 ==> (termsize:term->num)
                     ((t:num->term) ((SUC:num->num) (n:num))) <=
                     (termsize:term->num) (s:term) [5];
      assume !(s:term).
                 (NONWF:(term->term->bool)->term->bool)
                 (\(s:term) (t:term).
                      (functions_term:term->num#num->bool) (s:term) SUBSET
                      (A:num#num->bool) /\
                      (functions_term:term->num#num->bool) (t:term) SUBSET
                      (A:num#num->bool) /\
                      (s:term) << (t:term))
                 (s:term)
                 ==> (termsize:term->num) ((t:num->term) 0) <=
                     (termsize:term->num) (s:term) [6];
      (!(n:num).
           (t:num->term) ((SUC:num->num) (n:num)) <<
           (t:num->term) (n:num))
      ==> (!(n:num).
               (functions_term:term->num#num->bool)
               ((t:num->term) (n:num)) SUBSET
               (A:num#num->bool))
      ==> (F:bool) [7]
      proof
        assume !(n:num).
                   (t:num->term) ((SUC:num->num) (n:num)) <<
                   (t:num->term) (n:num) [8];
        assume !(n:num).
                   (functions_term:term->num#num->bool)
                   ((t:num->term) (n:num)) SUBSET
                   (A:num#num->bool) [9];
        !(n:num).
            ?(f:num) (args:(term)list).
                (t:num->term) (n:num) =
                (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
                (ALL:(term->bool)->(term)list->bool)
                (\(t:term).
                     ~(NONWF:(term->term->bool)->term->bool)
                      (\(s:term) (t:term).
                           (functions_term:term->num#num->bool)
                           (s:term) SUBSET
                           (A:num#num->bool) /\
                           (functions_term:term->num#num->bool)
                           (t:term) SUBSET
                           (A:num#num->bool) /\
                           (s:term) << (t:term))
                      (t:term))
                (args:(term)list) [10]
        proof
          let n be num;
          (?(v:num). (t:num->term) (n:num) = (V:num->term) (v:num))
          ==> (?(f:num) (args:(term)list).
                   (t:num->term) (n:num) =
                   (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
                   (ALL:(term->bool)->(term)list->bool)
                   (\(t:term).
                        ~(NONWF:(term->term->bool)->term->bool)
                         (\(s:term) (t:term).
                              (functions_term:term->num#num->bool)
                              (s:term) SUBSET
                              (A:num#num->bool) /\
                              (functions_term:term->num#num->bool)
                              (t:term) SUBSET
                              (A:num#num->bool) /\
                              (s:term) << (t:term))
                         (t:term))
                   (args:(term)list)) [11]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [LPO_CASES]),3,6,5,9,8;
          !(f:num).
              (?(l:(term)list).
                   (t:num->term) (n:num) =
                   (Fn:num->(term)list->term) (f:num) (l:(term)list))
              ==> (?(args:(term)list).
                       (t:num->term) (n:num) =
                       (Fn:num->(term)list->term) (f:num)
                       (args:(term)list) /\
                       (ALL:(term->bool)->(term)list->bool)
                       (\(t:term).
                            ~(NONWF:(term->term->bool)->term->bool)
                             (\(s:term) (t:term).
                                  (functions_term:term->num#num->bool)
                                  (s:term) SUBSET
                                  (A:num#num->bool) /\
                                  (functions_term:term->num#num->bool)
                                  (t:term) SUBSET
                                  (A:num#num->bool) /\
                                  (s:term) << (t:term))
                             (t:term))
                       (args:(term)list)) [12]
          proof
            let f be num;
            !(args:(term)list).
                (t:num->term) (n:num) =
                (Fn:num->(term)list->term) (f:num) (args:(term)list)
                ==> (t:num->term) (n:num) =
                    (Fn:num->(term)list->term) (f:num)
                    (args:(term)list) /\
                    (ALL:(term->bool)->(term)list->bool)
                    (\(t:term).
                         ~(NONWF:(term->term->bool)->term->bool)
                          (\(s:term) (t:term).
                               (functions_term:term->num#num->bool)
                               (s:term) SUBSET
                               (A:num#num->bool) /\
                               (functions_term:term->num#num->bool)
                               (t:term) SUBSET
                               (A:num#num->bool) /\
                               (s:term) << (t:term))
                          (t:term))
                    (args:(term)list) [13]
            proof
              let args be (term)list;
              (t:num->term) (n:num) =
              (Fn:num->(term)list->term) (f:num) (args:(term)list)
              ==> (t:num->term) (n:num) =
                  (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
                  (ALL:(term->bool)->(term)list->bool)
                  (\(t:term).
                       ~(NONWF:(term->term->bool)->term->bool)
                        (\(s:term) (t:term).
                             (functions_term:term->num#num->bool)
                             (s:term) SUBSET
                             (A:num#num->bool) /\
                             (functions_term:term->num#num->bool)
                             (t:term) SUBSET
                             (A:num#num->bool) /\
                             (s:term) << (t:term))
                        (t:term))
                  (args:(term)list) [14]
              proof
                assume (t:num->term) (n:num) =
                       (Fn:num->(term)list->term) (f:num)
                       (args:(term)list) [15];
                !(u:term).
                    (MEM:term->(term)list->bool) (u:term)
                    (args:(term)list)
                    ==> ~(NONWF:(term->term->bool)->term->bool)
                         (\(s:term) (t:term).
                              (functions_term:term->num#num->bool)
                              (s:term) SUBSET
                              (A:num#num->bool) /\
                              (functions_term:term->num#num->bool)
                              (t:term) SUBSET
                              (A:num#num->bool) /\
                              (s:term) << (t:term))
                         (u:term) [16]
                proof
                  let u be term;
                  (MEM:term->(term)list->bool) (u:term)
                  (args:(term)list)
                  ==> ~(NONWF:(term->term->bool)->term->bool)
                       (\(s:term) (t:term).
                            (functions_term:term->num#num->bool)
                            (s:term) SUBSET
                            (A:num#num->bool) /\
                            (functions_term:term->num#num->bool)
                            (t:term) SUBSET
                            (A:num#num->bool) /\
                            (s:term) << (t:term))
                       (u:term) [17]
                  proof
                    assume (MEM:term->(term)list->bool) (u:term)
                           (args:(term)list) [18];
                    (NONWF:(term->term->bool)->term->bool)
                    (\(s:term) (t:term).
                         (functions_term:term->num#num->bool) (s:term) SUBSET
                         (A:num#num->bool) /\
                         (functions_term:term->num#num->bool) (t:term) SUBSET
                         (A:num#num->bool) /\
                         (s:term) << (t:term))
                    (u:term)
                    ==> (F:bool) [19]
                    proof
                      assume (NONWF:(term->term->bool)->term->bool)
                             (\(s:term) (t:term).
                                (functions_term:term->num#num->bool)
                                (s:term) SUBSET
                                (A:num#num->bool) /\
                                (functions_term:term->num#num->bool)
                                (t:term) SUBSET
                                (A:num#num->bool) /\
                                (s:term) << (t:term))
                             (u:term) [20];
                      (n:num) = 0 ==> (F:bool) [21]
                      proof
                        assume (n:num) = 0 [22];
                        (NONWF:(term->term->bool)->term->bool)
                        (\(s:term) (t:term).
                             (functions_term:term->num#num->bool)
                             (s:term) SUBSET
                             (A:num#num->bool) /\
                             (functions_term:term->num#num->bool)
                             (t:term) SUBSET
                             (A:num#num->bool) /\
                             (s:term) << (t:term))
                        (u:term)
                        ==> (MEM:term->(term)list->bool) (u:term)
                            (args:(term)list)
                        ==> (t:num->term) 0 =
                            (Fn:num->(term)list->term) (f:num)
                            (args:(term)list)
                        ==> ~((termsize:term->num) ((t:num->term) 0) <=
                              (termsize:term->num) (u:term)) [23]
                        proof
                          assume (NONWF:(term->term->bool)->term->bool)
                                 (\(s:term) (t:term).
                                      (functions_term:term->num#num->bool)
                                      (s:term) SUBSET
                                      (A:num#num->bool) /\
                                      (functions_term:term->num#num->bool)
                                      (t:term) SUBSET
                                      (A:num#num->bool) /\
                                      (s:term) << (t:term))
                                 (u:term) [24];
                          assume (MEM:term->(term)list->bool) (u:term)
                                 (args:(term)list) [25];
                          assume (t:num->term) 0 =
                                 (Fn:num->(term)list->term) (f:num)
                                 (args:(term)list) [26];
                        qed
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC [NOT_LE; DESCENDANT_SMALLER]),3,5,9,8,26,25,24;
                        ~((termsize:term->num) ((t:num->term) 0) <=
                          (termsize:term->num) (u:term)) [27]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_THEN (parse_term "n = 0") SUBST_ALL_TAC),3,5,9,8,15,18,20,22,23;
                        ((NONWF:(term->term->bool)->term->bool)
                         (\(s:term) (t:term).
                              (functions_term:term->num#num->bool)
                              (s:term) SUBSET
                              (A:num#num->bool) /\
                              (functions_term:term->num#num->bool)
                              (t:term) SUBSET
                              (A:num#num->bool) /\
                              (s:term) << (t:term))
                         (u:term)
                         ==> (termsize:term->num) ((t:num->term) 0) <=
                             (termsize:term->num) (u:term))
                        ==> (F:bool) [28]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,5,9,8,15,18,20,22,27;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "u:term")))),3,6,5,9,8,15,18,20,22,28;
                      ~((n:num) = 0) ==> (F:bool) [29]
                      proof
                        assume ~((n:num) = 0) [30];
                        (!(x:num#num).
                             (x:num#num) =
                             (f:num),
                             (LENGTH:(term)list->num) (args:(term)list) \/
                             (?(x':num#num->bool).
                                  (x:num#num) IN (x':num#num->bool) /\
                                  (?(x:term).
                                       (MEM:term->(term)list->bool)
                                       (x:term)
                                       (args:(term)list) /\
                                       (x':num#num->bool) =
                                       (functions_term:term->num#num->bool)
                                       (x:term)))
                             ==> (x:num#num) IN (A:num#num->bool))
                        ==> (!(x:num#num).
                                 (x:num#num) IN
                                 (functions_term:term->num#num->bool)
                                 (u:term)
                                 ==> (x:num#num) IN (A:num#num->bool)) [31]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,6,8,15,18,20,30;
                        (functions_term:term->num#num->bool)
                        ((t:num->term) (n:num)) SUBSET
                        (A:num#num->bool)
                        ==> (functions_term:term->num#num->bool)
                            (u:term) SUBSET
                            (A:num#num->bool) [32]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [functions_term; SUBSET; IN_LIST_UNION; IN_INSERT; MEM_MAP; GSYM EX_MEM]),3,6,8,15,18,20,30,31;
                        (functions_term:term->num#num->bool) (u:term) SUBSET
                        (A:num#num->bool) [33] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_THEN (parse_term "!n:num. functions_term (t n) SUBSET A")
  ((o) MP_TAC (SPEC (parse_term "n:num")))),3,6,9,8,15,18,20,30,32;
                        (Fn:num->(term)list->term) (f:num)
                        (args:(term)list) =
                        (Fn:num->(term)list->term) (f:num)
                        (args:(term)list) /\
                        (MEM:term->(term)list->bool) (u:term)
                        (args:(term)list) /\
                        (u:term) subterm (u:term) [34]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [SUBTERM_REFL]),3,6,9,8,15,18,20,30;
                        ?(f':num) (args':(term)list) (u':term).
                            (Fn:num->(term)list->term) (f:num)
                            (args:(term)list) =
                            (Fn:num->(term)list->term) (f':num)
                            (args':(term)list) /\
                            (MEM:term->(term)list->bool) (u':term)
                            (args':(term)list) /\
                            (u:term) subterm (u':term) [35]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "f:num"; parse_term "args:term list"; parse_term "u:term"]),3,6,9,8,15,18,20,30,34;
                        (u:term) psubterm
                        (Fn:num->(term)list->term) (f:num)
                        (args:(term)list) [36]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [PSUBTERM_CASES]),3,6,9,8,15,18,20,30,35;
                        (u:term) <<
                        (Fn:num->(term)list->term) (f:num)
                        (args:(term)list) [37]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LPO_PSUBTERM),3,6,9,8,15,18,20,30,36;
                        (u:term) << (t:num->term) (n:num) [38]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,9,8,15,18,20,30,37;
                        (t:num->term) ((SUC:num->num) ((n:num) - 1)) <<
                        (t:num->term) ((n:num) - 1) [39]
                          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),3,6,9,8,15,18,20,30;
                        (t:num->term) (n:num) <<
                        (t:num->term) ((n:num) - 1) [40]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  (fun th ->
     GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV)
       [MATCH_MP (ARITH_RULE (parse_term "~(n = 0) ==> (n = SUC(n - 1))")) th])),3,6,9,8,15,18,20,30,39;
                        (u:term) << (t:num->term) (n:num) /\
                        (t:num->term) (n:num) <<
                        (t:num->term) ((n:num) - 1) [41]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,6,9,8,15,18,20,30,38,40;
                        ?(t':term).
                            (u:term) << (t':term) /\
                            (t':term) << (t:num->term) ((n:num) - 1) [42]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "(t:num->term)(n)")),3,6,9,8,15,18,20,30,41;
                        (u:term) << (t:num->term) ((n:num) - 1) [43]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LPO_TRANS),3,6,9,8,15,18,20,30,42;
                        (termsize:term->num) (u:term) <
                        (termsize:term->num)
                        ((Fn:num->(term)list->term) (f:num)
                        (args:(term)list)) [44]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DESCENDANT_SMALLER),3,6,9,8,15,18,20,30,18;
                        (functions_term:term->num#num->bool) (u:term) SUBSET
                        (A:num#num->bool) /\
                        (u:term) << (t:num->term) ((n:num) - 1) /\
                        (termsize:term->num) (u:term) <
                        (termsize:term->num)
                        ((Fn:num->(term)list->term) (f:num)
                        (args:(term)list)) [45]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT CONJ_TAC),3,6,9,8,15,18,20,30,33,43,44;
                        ~((functions_term:term->num#num->bool) (u:term) SUBSET
                          (A:num#num->bool) /\
                          (u:term) << (t:num->term) ((n:num) - 1)
                          ==> (termsize:term->num)
                              ((Fn:num->(term)list->term) (f:num)
                              (args:(term)list)) <=
                              (termsize:term->num) (u:term)) [46]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_IMP; GSYM CONJ_ASSOC; NOT_LE]),3,6,9,8,15,18,20,30,45;
                        ((NONWF:(term->term->bool)->term->bool)
                         (\(s:term) (t:term).
                              (functions_term:term->num#num->bool)
                              (s:term) SUBSET
                              (A:num#num->bool) /\
                              (functions_term:term->num#num->bool)
                              (t:term) SUBSET
                              (A:num#num->bool) /\
                              (s:term) << (t:term))
                         (u:term) /\
                         (functions_term:term->num#num->bool) (u:term) SUBSET
                         (A:num#num->bool) /\
                         (functions_term:term->num#num->bool)
                         ((t:num->term) ((n:num) - 1)) SUBSET
                         (A:num#num->bool) /\
                         (u:term) << (t:num->term) ((n:num) - 1)
                         ==> (termsize:term->num)
                             ((t:num->term)
                             ((SUC:num->num) ((n:num) - 1))) <=
                             (termsize:term->num) (u:term))
                        ==> (F:bool) [47]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "~(n = 0) ==> (SUC(n - 1) = n)")]),3,6,9,8,15,18,20,30,46;
                        (F:bool) [48]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPECL [parse_term "n - 1"; parse_term "u:term"]))),3,6,5,9,8,15,18,20,30,47;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),3,6,5,9,8,15,18,20,30,48;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),3,6,5,9,8,15,18,20,21,29;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,6,5,9,8,15,18,19;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_TAC),3,6,5,9,8,15,17;
                !(x:term).
                    (MEM:term->(term)list->bool) (x:term)
                    (args:(term)list)
                    ==> ~(NONWF:(term->term->bool)->term->bool)
                         (\(s:term) (t:term).
                              (functions_term:term->num#num->bool)
                              (s:term) SUBSET
                              (A:num#num->bool) /\
                              (functions_term:term->num#num->bool)
                              (t:term) SUBSET
                              (A:num#num->bool) /\
                              (s:term) << (t:term))
                         (x:term) [49]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "u:term")),3,6,5,9,8,15,16;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [GSYM ALL_MEM]),3,6,5,9,8,15,49;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_TAC),3,6,5,9,8,14;
            !(l:(term)list).
                (t:num->term) (n:num) =
                (Fn:num->(term)list->term) (f:num) (l:(term)list)
                ==> (t:num->term) (n:num) =
                    (Fn:num->(term)list->term) (f:num) (l:(term)list) /\
                    (ALL:(term->bool)->(term)list->bool)
                    (\(t:term).
                         ~(NONWF:(term->term->bool)->term->bool)
                          (\(s:term) (t:term).
                               (functions_term:term->num#num->bool)
                               (s:term) SUBSET
                               (A:num#num->bool) /\
                               (functions_term:term->num#num->bool)
                               (t:term) SUBSET
                               (A:num#num->bool) /\
                               (s:term) << (t:term))
                          (t:term))
                    (l:(term)list) [50]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "args:term list")),3,6,5,9,8,13;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),3,6,5,9,8,50;
          !(s:num).
              (?(l:(term)list).
                   (t:num->term) (n:num) =
                   (Fn:num->(term)list->term) (s:num) (l:(term)list))
              ==> (?(args:(term)list).
                       (t:num->term) (n:num) =
                       (Fn:num->(term)list->term) (s:num)
                       (args:(term)list) /\
                       (ALL:(term->bool)->(term)list->bool)
                       (\(t:term).
                            ~(NONWF:(term->term->bool)->term->bool)
                             (\(s:term) (t:term).
                                  (functions_term:term->num#num->bool)
                                  (s:term) SUBSET
                                  (A:num#num->bool) /\
                                  (functions_term:term->num#num->bool)
                                  (t:term) SUBSET
                                  (A:num#num->bool) /\
                                  (s:term) << (t:term))
                             (t:term))
                       (args:(term)list)) [51]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "f:num")),3,6,5,9,8,12;
          (?(s:num) (l:(term)list).
               (t:num->term) (n:num) =
               (Fn:num->(term)list->term) (s:num) (l:(term)list))
          ==> (?(f:num) (args:(term)list).
                   (t:num->term) (n:num) =
                   (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
                   (ALL:(term->bool)->(term)list->bool)
                   (\(t:term).
                        ~(NONWF:(term->term->bool)->term->bool)
                         (\(s:term) (t:term).
                              (functions_term:term->num#num->bool)
                              (s:term) SUBSET
                              (A:num#num->bool) /\
                              (functions_term:term->num#num->bool)
                              (t:term) SUBSET
                              (A:num#num->bool) /\
                              (s:term) << (t:term))
                         (t:term))
                   (args:(term)list)) [52]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MONO_EXISTS),3,6,5,9,8,51;
          (?(v:num). (t:num->term) (n:num) = (V:num->term) (v:num)) \/
          (?(s:num) (l:(term)list).
               (t:num->term) (n:num) =
               (Fn:num->(term)list->term) (s:num) (l:(term)list))
          ==> (?(f:num) (args:(term)list).
                   (t:num->term) (n:num) =
                   (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
                   (ALL:(term->bool)->(term)list->bool)
                   (\(t:term).
                        ~(NONWF:(term->term->bool)->term->bool)
                         (\(s:term) (t:term).
                              (functions_term:term->num#num->bool)
                              (s:term) SUBSET
                              (A:num#num->bool) /\
                              (functions_term:term->num#num->bool)
                              (t:term) SUBSET
                              (A:num#num->bool) /\
                              (s:term) << (t:term))
                         (t:term))
                   (args:(term)list)) [53]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (DISCH_THEN (DISJ_CASES_THEN MP_TAC)),3,6,5,9,8,11,52;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MP_TAC (SPEC (parse_term "(t:num->term) n") term_CASES)),3,6,5,9,8,53;
        !(fn:num->num) (args:num->(term)list).
            (!(n:num) (x:term).
                 (MEM:term->(term)list->bool) (x:term)
                 ((args:num->(term)list) (n:num))
                 ==> ~(NONWF:(term->term->bool)->term->bool)
                      (\(s:term) (t:term).
                           (functions_term:term->num#num->bool)
                           (s:term) SUBSET
                           (A:num#num->bool) /\
                           (functions_term:term->num#num->bool)
                           (t:term) SUBSET
                           (A:num#num->bool) /\
                           (s:term) << (t:term))
                      (x:term))
            ==> (!(n:num).
                     (t:num->term) (n:num) =
                     (Fn:num->(term)list->term) ((fn:num->num) (n:num))
                     ((args:num->(term)list) (n:num)))
            ==> (F:bool) [54]
        proof
          let fn be num->num;
          let args be num->(term)list;
          assume !(n:num) (x:term).
                     (MEM:term->(term)list->bool) (x:term)
                     ((args:num->(term)list) (n:num))
                     ==> ~(NONWF:(term->term->bool)->term->bool)
                          (\(s:term) (t:term).
                               (functions_term:term->num#num->bool)
                               (s:term) SUBSET
                               (A:num#num->bool) /\
                               (functions_term:term->num#num->bool)
                               (t:term) SUBSET
                               (A:num#num->bool) /\
                               (s:term) << (t:term))
                          (x:term) [55];
          assume !(n:num).
                     (t:num->term) (n:num) =
                     (Fn:num->(term)list->term) ((fn:num->num) (n:num))
                     ((args:num->(term)list) (n:num)) [56];
          !(n:num).
              (fn:num->num) (n:num),
              (LENGTH:(term)list->num) ((args:num->(term)list) (n:num)) IN
              (A:num#num->bool) [57]
          proof
            let n be num;
            (fn:num->num) (n:num),
            (LENGTH:(term)list->num) ((args:num->(term)list) (n:num)) IN
            (functions_term:term->num#num->bool)
            ((t:num->term) (n:num)) [58]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [functions_term; IN_INSERT]),3,6,5,8,56,55;
            (!(x:num#num).
                 (x:num#num) IN
                 (functions_term:term->num#num->bool)
                 ((t:num->term) (n:num))
                 ==> (x:num#num) IN (A:num#num->bool))
            ==> (fn:num->num) (n:num),
                (LENGTH:(term)list->num)
                ((args:num->(term)list) (n:num)) IN
                (A:num#num->bool) [59]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),3,6,5,8,56,55,58;
            (!(n:num).
                 (functions_term:term->num#num->bool)
                 ((t:num->term) (n:num)) SUBSET
                 (A:num#num->bool))
            ==> (fn:num->num) (n:num),
                (LENGTH:(term)list->num)
                ((args:num->(term)list) (n:num)) IN
                (A:num#num->bool) [60]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (REWRITE_RULE [SUBSET])) (SPEC (parse_term "n:num")))),3,6,5,8,56,55,59;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!n:num. functions_term (t n) SUBSET A")),3,6,5,9,8,56,55,60;
          (FINITE:(num#num->bool)->bool) (A:num#num->bool) /\
          (!(n:num).
               (fn:num->num) (n:num),
               (LENGTH:(term)list->num)
               ((args:num->(term)list) (n:num)) IN
               (A:num#num->bool)) [61]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,5,9,8,56,55,57;
          ?(s:num#num->bool).
              (FINITE:(num#num->bool)->bool) (s:num#num->bool) /\
              (!(n:num).
                   (fn:num->num) (n:num),
                   (LENGTH:(term)list->num)
                   ((args:num->(term)list) (n:num)) IN
                   (s:num#num->bool)) [62]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "A:num#num->bool")),3,6,5,9,8,56,55,61;
          ?(far:num#num) (s:num->num).
              (subseq:(num->num)->bool) (s:num->num) /\
              (!(n:num).
                   (fn:num->num) ((s:num->num) (n:num)),
                   (LENGTH:(term)list->num)
                   ((args:num->(term)list) ((s:num->num) (n:num))) =
                   (far:num#num)) [63]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SEQUENCE_PARTITION_LEMMA),3,6,5,9,8,56,55,62;
          !(ar:num) (f:num) (k:num->num).
              (!(n:num).
                   (LENGTH:(term)list->num)
                   ((args:num->(term)list) ((k:num->num) (n:num))) =
                   (ar:num))
              ==> (!(n:num).
                       (fn:num->num) ((k:num->num) (n:num)) = (f:num))
              ==> (subseq:(num->num)->bool) (k:num->num)
              ==> (F:bool) [64]
          proof
            let ar f be num;
            let k be num->num;
            assume !(n:num).
                       (LENGTH:(term)list->num)
                       ((args:num->(term)list) ((k:num->num) (n:num))) =
                       (ar:num) [65];
            assume !(n:num).
                       (fn:num->num) ((k:num->num) (n:num)) = (f:num) [66];
            assume (subseq:(num->num)->bool) (k:num->num) [67];
            !(n:num) (d:num).
                (t:num->term) ((n:num) + (d:num)) <<
                (t:num->term) (n:num) \/
                (t:num->term) ((n:num) + (d:num)) =
                (t:num->term) (n:num) [68]
            proof
              let n be num;
              (t:num->term) ((n:num) + 0) << (t:num->term) (n:num) \/
              (t:num->term) ((n:num) + 0) = (t:num->term) (n:num) [69]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (REWRITE_TAC [ADD_CLAUSES]),3,6,5,9,8,56,55,67,66,65;
              !(d:num).
                  (t:num->term) ((n:num) + (d:num)) <<
                  (t:num->term) (n:num) \/
                  (t:num->term) ((n:num) + (d:num)) =
                  (t:num->term) (n:num)
                  ==> (t:num->term) ((n:num) + (SUC:num->num) (d:num)) <<
                      (t:num->term) (n:num) \/
                      (t:num->term) ((n:num) + (SUC:num->num) (d:num)) =
                      (t:num->term) (n:num) [70]
              proof
                let d be num;
                assume (t:num->term) ((n:num) + (d:num)) <<
                       (t:num->term) (n:num) \/
                       (t:num->term) ((n:num) + (d:num)) =
                       (t:num->term) (n:num) [71];
                (t:num->term) ((SUC:num->num) ((n:num) + (d:num))) <<
                (t:num->term) (n:num) \/
                (t:num->term) ((SUC:num->num) ((n:num) + (d:num))) =
                (t:num->term) (n:num) [72]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LPO_TRANS]),3,6,5,9,8,56,55,67,66,65,71;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),3,6,5,9,8,56,55,67,66,65,71,72;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (INDUCT_TAC),3,6,5,9,8,56,55,67,66,65,69,70;
            !(m:num) (n:num).
                (m:num) <= (n:num)
                ==> (t:num->term) (n:num) << (t:num->term) (m:num) \/
                    (t:num->term) (n:num) = (t:num->term) (m:num) [73] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (SUBGOAL_THEN (parse_term "!n d. t(n + d) << t(n) \\/ (t(n + d) = t(n))")
  (fun th -> MESON_TAC [th; LE_EXISTS])),3,6,5,9,8,56,55,67,66,65,68;
            (!(m:num) (n:num).
                 (m:num) <= (n:num)
                 ==> (t:num->term) (n:num) << (t:num->term) (m:num) \/
                     (t:num->term) (n:num) = (t:num->term) (m:num))
            ==> (F:bool) [74]
            proof
              assume !(m:num) (n:num).
                         (m:num) <= (n:num)
                         ==> (t:num->term) (n:num) <<
                             (t:num->term) (m:num) \/
                             (t:num->term) (n:num) =
                             (t:num->term) (m:num) [75];
              !(m:num) (n:num).
                  (SUC:num->num) (m:num) <= (n:num)
                  ==> (t:num->term) (n:num) << (t:num->term) (m:num) [76]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LPO_TRANS]),3,6,5,9,8,56,55,67,66,65,75;
              !(m:num) (n:num).
                  (m:num) < (n:num)
                  ==> (t:num->term) (n:num) << (t:num->term) (m:num) [77]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [GSYM LE_SUC_LT]),3,6,5,9,8,56,55,67,66,65,75,76;
              (!(n:num).
                   (k:num->num) (n:num) <
                   (k:num->num) ((SUC:num->num) (n:num)))
              ==> (!(n:num).
                       (k:num->num) (n:num) <
                       (k:num->num) ((SUC:num->num) (n:num))
                       ==> (t:num->term)
                           ((k:num->num) ((SUC:num->num) (n:num))) <<
                           (t:num->term) ((k:num->num) (n:num)))
              ==> (F:bool) [78]
              proof
                assume !(n:num).
                           (k:num->num) (n:num) <
                           (k:num->num) ((SUC:num->num) (n:num)) [79];
                !(n:num) (a:term).
                    (MEM:term->(term)list->bool) (a:term)
                    ((args:num->(term)list) (n:num))
                    ==> (functions_term:term->num#num->bool) (a:term) SUBSET
                        (A:num#num->bool) [80]
                proof
                  let n be num;
                  let a be term;
                  (!(x:num#num).
                       (x:num#num) =
                       (fn:num->num) (n:num),
                       (LENGTH:(term)list->num)
                       ((args:num->(term)list) (n:num)) \/
                       (?(x':num#num->bool).
                            (x:num#num) IN (x':num#num->bool) /\
                            (?(x:term).
                                 (MEM:term->(term)list->bool) (x:term)
                                 ((args:num->(term)list) (n:num)) /\
                                 (x':num#num->bool) =
                                 (functions_term:term->num#num->bool)
                                 (x:term)))
                       ==> (x:num#num) IN (A:num#num->bool))
                  ==> (MEM:term->(term)list->bool) (a:term)
                      ((args:num->(term)list) (n:num))
                  ==> (!(x:num#num).
                           (x:num#num) IN
                           (functions_term:term->num#num->bool)
                           (a:term)
                           ==> (x:num#num) IN (A:num#num->bool)) [81]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,6,5,8,56,55,67,66,65,75,79;
                  (functions_term:term->num#num->bool)
                  ((t:num->term) (n:num)) SUBSET
                  (A:num#num->bool)
                  ==> (MEM:term->(term)list->bool) (a:term)
                      ((args:num->(term)list) (n:num))
                  ==> (functions_term:term->num#num->bool) (a:term) SUBSET
                      (A:num#num->bool) [82]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC
  [functions_term; SUBSET; IN_LIST_UNION; IN_INSERT; MEM_MAP; GSYM EX_MEM]),3,6,5,8,56,55,67,66,65,75,79,81;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_THEN (parse_term "!n:num. functions_term (t n) SUBSET A")
  ((o) MP_TAC (SPEC (parse_term "n:num")))),3,6,5,9,8,56,55,67,66,65,75,79,82;
                !(a:term) (n:num).
                    (MEM:term->(term)list->bool) (a:term)
                    ((args:num->(term)list) (n:num))
                    ==> (functions_term:term->num#num->bool) (a:term) SUBSET
                        (A:num#num->bool) [83]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),3,6,5,9,8,56,55,67,66,65,75,79,80;
                (!(a:term) (n:num).
                     (MEM:term->(term)list->bool) (a:term)
                     ((args:num->(term)list) (n:num))
                     ==> (functions_term:term->num#num->bool) (a:term) SUBSET
                         (A:num#num->bool))
                ==> ~(!(n:num).
                          (?(gi:term).
                               (MEM:term->(term)list->bool) (gi:term)
                               ((args:num->(term)list)
                               ((k:num->num) (n:num))) /\
                               ((Fn:num->(term)list->term) (f:num)
                                ((args:num->(term)list)
                                ((k:num->num) ((SUC:num->num) (n:num)))) <<
                                (gi:term) \/
                                (Fn:num->(term)list->term) (f:num)
                                ((args:num->(term)list)
                                ((k:num->num) ((SUC:num->num) (n:num)))) =
                                (gi:term))) \/
                          (!(fi:term).
                               (MEM:term->(term)list->bool) (fi:term)
                               ((args:num->(term)list)
                               ((k:num->num) ((SUC:num->num) (n:num))))
                               ==> (fi:term) <<
                                   (Fn:num->(term)list->term) (f:num)
                                   ((args:num->(term)list)
                                   ((k:num->num) (n:num)))) /\
                          ((LENGTH:(term)list->num)
                           ((args:num->(term)list)
                           ((k:num->num) ((SUC:num->num) (n:num)))) <
                           (LENGTH:(term)list->num)
                           ((args:num->(term)list)
                           ((k:num->num) (n:num))) \/
                           (LEX:(term->term->bool)->(term)list->(term)list->bool)
                           ((<<):term->term->bool)
                           ((args:num->(term)list)
                           ((k:num->num) ((SUC:num->num) (n:num))))
                           ((args:num->(term)list)
                           ((k:num->num) (n:num))))) [84]
                proof
                  assume !(a:term) (n:num).
                             (MEM:term->(term)list->bool) (a:term)
                             ((args:num->(term)list) (n:num))
                             ==> (functions_term:term->num#num->bool)
                                 (a:term) SUBSET
                                 (A:num#num->bool) [85];
                  !(n:num) (a:term).
                      ~((MEM:term->(term)list->bool) (a:term)
                        ((args:num->(term)list) ((k:num->num) (n:num))) /\
                        ((Fn:num->(term)list->term) (f:num)
                         ((args:num->(term)list)
                         ((k:num->num) ((SUC:num->num) (n:num)))) <<
                         (a:term) \/
                         (Fn:num->(term)list->term) (f:num)
                         ((args:num->(term)list)
                         ((k:num->num) ((SUC:num->num) (n:num)))) =
                         (a:term))) [86]
                  proof
                    let n be num;
                    let a be term;
                    (MEM:term->(term)list->bool) (a:term)
                    ((args:num->(term)list) ((k:num->num) (n:num)))
                    ==> ~((Fn:num->(term)list->term) (f:num)
                          ((args:num->(term)list)
                          ((k:num->num) ((SUC:num->num) (n:num)))) <<
                          (a:term)) /\
                        ~((Fn:num->(term)list->term) (f:num)
                          ((args:num->(term)list)
                          ((k:num->num) ((SUC:num->num) (n:num)))) =
                          (a:term)) [87]
                    proof
                      assume (MEM:term->(term)list->bool) (a:term)
                             ((args:num->(term)list)
                             ((k:num->num) (n:num))) [88];
                      (Fn:num->(term)list->term) (f:num)
                      ((args:num->(term)list)
                      ((k:num->num) ((SUC:num->num) (n:num)))) <<
                      (a:term) \/
                      (Fn:num->(term)list->term) (f:num)
                      ((args:num->(term)list)
                      ((k:num->num) ((SUC:num->num) (n:num)))) =
                      (a:term)
                      ==> (?(s:num->term).
                               (s:num->term) 0 = (a:term) /\
                               (!(n:num).
                                    (functions_term:term->num#num->bool)
                                    ((s:num->term)
                                    ((SUC:num->num) (n:num))) SUBSET
                                    (A:num#num->bool) /\
                                    (functions_term:term->num#num->bool)
                                    ((s:num->term) (n:num)) SUBSET
                                    (A:num#num->bool) /\
                                    (s:num->term)
                                    ((SUC:num->num) (n:num)) <<
                                    (s:num->term) (n:num))) [89]
                      proof
                        assume (Fn:num->(term)list->term) (f:num)
                               ((args:num->(term)list)
                               ((k:num->num) ((SUC:num->num) (n:num)))) <<
                               (a:term) \/
                               (Fn:num->(term)list->term) (f:num)
                               ((args:num->(term)list)
                               ((k:num->num) ((SUC:num->num) (n:num)))) =
                               (a:term) [90];
                        !(m:num).
                            (functions_term:term->num#num->bool)
                            ((t:num->term)
                            ((k:num->num) ((SUC:num->num) (n:num)) +
                             (SUC:num->num) (m:num))) SUBSET
                            (A:num#num->bool) /\
                            (functions_term:term->num#num->bool)
                            (if (m:num) = 0
                             then (a:term)
                             else (t:num->term)
                                  ((k:num->num)
                                   ((SUC:num->num) (n:num)) +
                                   (m:num))) SUBSET
                            (A:num#num->bool) /\
                            (t:num->term)
                            ((k:num->num) ((SUC:num->num) (n:num)) +
                             (SUC:num->num) (m:num)) <<
                            (if (m:num) = 0
                             then (a:term)
                             else (t:num->term)
                                  ((k:num->num)
                                   ((SUC:num->num) (n:num)) +
                                   (m:num))) [91]
                        proof
                          let m be num;
                          (m:num) = 0
                          ==> (functions_term:term->num#num->bool)
                              ((t:num->term)
                              ((k:num->num) ((SUC:num->num) (n:num)) +
                               (SUC:num->num) (m:num))) SUBSET
                              (A:num#num->bool) /\
                              (functions_term:term->num#num->bool)
                              (a:term) SUBSET
                              (A:num#num->bool) /\
                              (t:num->term)
                              ((k:num->num) ((SUC:num->num) (n:num)) +
                               (SUC:num->num) (m:num)) <<
                              (a:term) [92]
                          proof
                            assume (m:num) = 0 [93];
                            (functions_term:term->num#num->bool)
                            ((t:num->term)
                            ((k:num->num) ((SUC:num->num) (n:num)) +
                             (SUC:num->num) (m:num))) SUBSET
                            (A:num#num->bool) [94]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,6,5,9,8,56,55,67,66,65,75,79,85,88,90,93;
                            (functions_term:term->num#num->bool)
                            (a:term) SUBSET
                            (A:num#num->bool) [95]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),3,6,5,9,8,56,55,67,66,65,75,79,85,88,90,93;
                            (Fn:num->(term)list->term) (f:num)
                            ((args:num->(term)list)
                            ((k:num->num) ((SUC:num->num) (n:num)))) <<
                            (a:term) \/
                            (Fn:num->(term)list->term) (f:num)
                            ((args:num->(term)list)
                            ((k:num->num) ((SUC:num->num) (n:num)))) =
                            (a:term)
                            ==> (Fn:num->(term)list->term)
                                ((fn:num->num)
                                ((SUC:num->num)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 0)))
                                ((args:num->(term)list)
                                ((SUC:num->num)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 0))) <<
                                (Fn:num->(term)list->term)
                                ((fn:num->num)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 0))
                                ((args:num->(term)list)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 0))
                            ==> (Fn:num->(term)list->term)
                                ((fn:num->num)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 0))
                                ((args:num->(term)list)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 0)) <<
                                (Fn:num->(term)list->term) (f:num)
                                ((args:num->(term)list)
                                ((k:num->num) ((SUC:num->num) (n:num)))) \/
                                (Fn:num->(term)list->term)
                                ((fn:num->num)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 0))
                                ((args:num->(term)list)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 0)) =
                                (Fn:num->(term)list->term) (f:num)
                                ((args:num->(term)list)
                                ((k:num->num) ((SUC:num->num) (n:num))))
                            ==> (Fn:num->(term)list->term)
                                ((fn:num->num)
                                ((SUC:num->num)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 0)))
                                ((args:num->(term)list)
                                ((SUC:num->num)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 0))) <<
                                (a:term) [96]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (MESON_TAC [LPO_TRANS]),3,6,5,9,56,55,67,66,65,75,79,85,88,93;
                            (Fn:num->(term)list->term) (f:num)
                            ((args:num->(term)list)
                            ((k:num->num) ((SUC:num->num) (n:num)))) <<
                            (a:term) \/
                            (Fn:num->(term)list->term) (f:num)
                            ((args:num->(term)list)
                            ((k:num->num) ((SUC:num->num) (n:num)))) =
                            (a:term)
                            ==> (t:num->term)
                                ((SUC:num->num)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 (m:num))) <<
                                (t:num->term)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 (m:num))
                            ==> (t:num->term)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 (m:num)) <<
                                (t:num->term)
                                ((k:num->num) ((SUC:num->num) (n:num))) \/
                                (t:num->term)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 (m:num)) =
                                (t:num->term)
                                ((k:num->num) ((SUC:num->num) (n:num)))
                            ==> (t:num->term)
                                ((SUC:num->num)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 (m:num))) <<
                                (a:term) [97]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,5,9,56,55,67,66,65,75,79,85,88,93,96;
                            (t:num->term)
                            ((SUC:num->num)
                            ((k:num->num) ((SUC:num->num) (n:num)) +
                             (m:num))) <<
                            (t:num->term)
                            ((k:num->num) ((SUC:num->num) (n:num)) +
                             (m:num))
                            ==> (t:num->term)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 (m:num)) <<
                                (t:num->term)
                                ((k:num->num) ((SUC:num->num) (n:num))) \/
                                (t:num->term)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 (m:num)) =
                                (t:num->term)
                                ((k:num->num) ((SUC:num->num) (n:num)))
                            ==> (t:num->term)
                                ((SUC:num->num)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 (m:num))) <<
                                (a:term) [98]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (check ((o) is_disj concl)))),3,6,5,9,56,55,67,66,65,75,79,85,88,90,93,97;
                            (t:num->term)
                            ((SUC:num->num)
                            ((k:num->num) ((SUC:num->num) (n:num)) +
                             (m:num))) <<
                            (t:num->term)
                            ((k:num->num) ((SUC:num->num) (n:num)) +
                             (m:num))
                            ==> (t:num->term)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 (m:num)) <<
                                (t:num->term)
                                ((k:num->num) ((SUC:num->num) (n:num))) \/
                                (t:num->term)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 (m:num)) =
                                (t:num->term)
                                ((k:num->num) ((SUC:num->num) (n:num)))
                            ==> (t:num->term)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 (SUC:num->num) (m:num)) <<
                                (a:term) [99]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES]),3,6,5,9,56,55,67,66,65,75,79,85,88,90,93,98;
                            (!(n:num).
                                 (t:num->term) ((SUC:num->num) (n:num)) <<
                                 (t:num->term) (n:num))
                            ==> (t:num->term)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 (m:num)) <<
                                (t:num->term)
                                ((k:num->num) ((SUC:num->num) (n:num))) \/
                                (t:num->term)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 (m:num)) =
                                (t:num->term)
                                ((k:num->num) ((SUC:num->num) (n:num)))
                            ==> (t:num->term)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 (SUC:num->num) (m:num)) <<
                                (a:term) [100]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "k(SUC n) + m")))),3,6,5,9,56,55,67,66,65,75,79,85,88,90,93,99;
                            (t:num->term)
                            ((k:num->num) ((SUC:num->num) (n:num)) +
                             (m:num)) <<
                            (t:num->term)
                            ((k:num->num) ((SUC:num->num) (n:num))) \/
                            (t:num->term)
                            ((k:num->num) ((SUC:num->num) (n:num)) +
                             (m:num)) =
                            (t:num->term)
                            ((k:num->num) ((SUC:num->num) (n:num)))
                            ==> (t:num->term)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 (SUC:num->num) (m:num)) <<
                                (a:term) [101]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "!n:num. t(SUC n) << t n")),3,6,5,9,8,56,55,67,66,65,75,79,85,88,90,93,100;
                            ((k:num->num) ((SUC:num->num) (n:num)) <=
                             (k:num->num) ((SUC:num->num) (n:num)) +
                             (m:num)
                             ==> (t:num->term)
                                 ((k:num->num) ((SUC:num->num) (n:num)) +
                                  (m:num)) <<
                                 (t:num->term)
                                 ((k:num->num)
                                 ((SUC:num->num) (n:num))) \/
                                 (t:num->term)
                                 ((k:num->num) ((SUC:num->num) (n:num)) +
                                  (m:num)) =
                                 (t:num->term)
                                 ((k:num->num)
                                 ((SUC:num->num) (n:num))))
                            ==> (t:num->term)
                                ((k:num->num) ((SUC:num->num) (n:num)) +
                                 (SUC:num->num) (m:num)) <<
                                (a:term) [102]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LE_ADD]),3,6,5,9,8,56,55,67,66,65,75,79,85,88,90,93,101;
                            (t:num->term)
                            ((k:num->num) ((SUC:num->num) (n:num)) +
                             (SUC:num->num) (m:num)) <<
                            (a:term) [103]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC (SPECL [parse_term "k(SUC n):num"; parse_term "k(SUC n) + m"]))),3,6,5,9,8,56,55,67,66,65,75,79,85,88,90,93,102;
                            (functions_term:term->num#num->bool)
                            (a:term) SUBSET
                            (A:num#num->bool) /\
                            (t:num->term)
                            ((k:num->num) ((SUC:num->num) (n:num)) +
                             (SUC:num->num) (m:num)) <<
                            (a:term) [104]
                              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,6,5,9,8,56,55,67,66,65,75,79,85,88,90,93,95,103;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),3,6,5,9,8,56,55,67,66,65,75,79,85,88,90,93,94,104;
                          ~((m:num) = 0)
                          ==> (functions_term:term->num#num->bool)
                              ((t:num->term)
                              ((k:num->num) ((SUC:num->num) (n:num)) +
                               (SUC:num->num) (m:num))) SUBSET
                              (A:num#num->bool) /\
                              (functions_term:term->num#num->bool)
                              ((t:num->term)
                              ((k:num->num) ((SUC:num->num) (n:num)) +
                               (m:num))) SUBSET
                              (A:num#num->bool) /\
                              (t:num->term)
                              ((k:num->num) ((SUC:num->num) (n:num)) +
                               (SUC:num->num) (m:num)) <<
                              (t:num->term)
                              ((k:num->num) ((SUC:num->num) (n:num)) +
                               (m:num)) [105]
                          proof
                            assume ~((m:num) = 0) [106];
                            (functions_term:term->num#num->bool)
                            ((t:num->term)
                            ((k:num->num) ((SUC:num->num) (n:num)) +
                             (SUC:num->num) (m:num))) SUBSET
                            (A:num#num->bool) /\
                            (functions_term:term->num#num->bool)
                            ((t:num->term)
                            ((k:num->num) ((SUC:num->num) (n:num)) +
                             (m:num))) SUBSET
                            (A:num#num->bool) /\
                            (t:num->term)
                            ((k:num->num) ((SUC:num->num) (n:num)) +
                             (SUC:num->num) (m:num)) <<
                            (t:num->term)
                            ((k:num->num) ((SUC:num->num) (n:num)) +
                             (m:num)) [107]
                              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [ADD_CLAUSES]),3,6,5,9,8,56,55,67,66,65,75,79,85,88,90,106;
                          qed
                            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),3,6,5,9,8,56,55,67,66,65,75,79,85,88,90,106,107;
                        qed
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (COND_CASES_TAC),3,6,5,9,8,56,55,67,66,65,75,79,85,88,90,92,105;
                        !(n':num).
                            (functions_term:term->num#num->bool)
                            ((t:num->term)
                            ((k:num->num) ((SUC:num->num) (n:num)) +
                             (SUC:num->num) (n':num))) SUBSET
                            (A:num#num->bool) /\
                            (functions_term:term->num#num->bool)
                            (if (n':num) = 0
                             then (a:term)
                             else (t:num->term)
                                  ((k:num->num)
                                   ((SUC:num->num) (n:num)) +
                                   (n':num))) SUBSET
                            (A:num#num->bool) /\
                            (t:num->term)
                            ((k:num->num) ((SUC:num->num) (n:num)) +
                             (SUC:num->num) (n':num)) <<
                            (if (n':num) = 0
                             then (a:term)
                             else (t:num->term)
                                  ((k:num->num)
                                   ((SUC:num->num) (n:num)) +
                                   (n':num))) [108]
                          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "m:num")),3,6,5,9,8,56,55,67,66,65,75,79,85,88,90,91;
                        (\(r:num).
                             if (r:num) = 0
                             then (a:term)
                             else (t:num->term)
                                  ((k:num->num)
                                   ((SUC:num->num) (n:num)) +
                                   (r:num)))
                        0 =
                        (a:term) /\
                        (!(n':num).
                             (functions_term:term->num#num->bool)
                             ((\(r:num).
                                   if (r:num) = 0
                                   then (a:term)
                                   else (t:num->term)
                                        ((k:num->num)
                                         ((SUC:num->num) (n:num)) +
                                         (r:num)))
                             ((SUC:num->num) (n':num))) SUBSET
                             (A:num#num->bool) /\
                             (functions_term:term->num#num->bool)
                             ((\(r:num).
                                   if (r:num) = 0
                                   then (a:term)
                                   else (t:num->term)
                                        ((k:num->num)
                                         ((SUC:num->num) (n:num)) +
                                         (r:num)))
                             (n':num)) SUBSET
                             (A:num#num->bool) /\
                             (\(r:num).
                                  if (r:num) = 0
                                  then (a:term)
                                  else (t:num->term)
                                       ((k:num->num)
                                        ((SUC:num->num) (n:num)) +
                                        (r:num)))
                             ((SUC:num->num) (n':num)) <<
                             (\(r:num).
                                  if (r:num) = 0
                                  then (a:term)
                                  else (t:num->term)
                                       ((k:num->num)
                                        ((SUC:num->num) (n:num)) +
                                        (r:num)))
                             (n':num)) [109]
                          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NOT_SUC])),3,6,5,9,8,56,55,67,66,65,75,79,85,88,90,108;
                      qed
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "\\r:num. if r = 0 then a:term else t(k(SUC n) + r)")),3,6,5,9,8,56,55,67,66,65,75,79,85,88,90,109;
                      ~(?(s:num->term).
                            (s:num->term) 0 = (a:term) /\
                            (!(n:num).
                                 (\(s:term) (t:term).
                                      (functions_term:term->num#num->bool)
                                      (s:term) SUBSET
                                      (A:num#num->bool) /\
                                      (functions_term:term->num#num->bool)
                                      (t:term) SUBSET
                                      (A:num#num->bool) /\
                                      (s:term) << (t:term))
                                 ((s:num->term)
                                 ((SUC:num->num) (n:num)))
                                 ((s:num->term) (n:num))))
                      ==> ~((Fn:num->(term)list->term) (f:num)
                            ((args:num->(term)list)
                            ((k:num->num) ((SUC:num->num) (n:num)))) <<
                            (a:term)) /\
                          ~((Fn:num->(term)list->term) (f:num)
                            ((args:num->(term)list)
                            ((k:num->num) ((SUC:num->num) (n:num)))) =
                            (a:term)) [110]
                        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [NONWF; TAUT (parse_term "~p ==> ~q /\\ ~r <=> q \\/ r ==> p")])),3,6,5,9,8,56,55,67,66,65,75,79,85,88,89;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM
  ((o) ((o) MP_TAC (GEN_REWRITE_RULE RAND_CONV [NONWF]))
     (C MATCH_MP (ASSUME (parse_term "MEM (a:term) (args((k:num->num) n))"))))),3,6,5,9,8,56,55,67,66,65,75,79,85,88,110;
                    ~(MEM:term->(term)list->bool) (a:term)
                     ((args:num->(term)list) ((k:num->num) (n:num))) \/
                    ~((Fn:num->(term)list->term) (f:num)
                      ((args:num->(term)list)
                      ((k:num->num) ((SUC:num->num) (n:num)))) <<
                      (a:term)) /\
                    ~((Fn:num->(term)list->term) (f:num)
                      ((args:num->(term)list)
                      ((k:num->num) ((SUC:num->num) (n:num)))) =
                      (a:term)) [111]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC (TAUT (parse_term "(a ==> b) ==> ~a \\/ b"))),3,6,5,9,8,56,55,67,66,65,75,79,85,87;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [DE_MORGAN_THM]),3,6,5,9,8,56,55,67,66,65,75,79,85,111;
                  (!(n:num).
                       (LENGTH:(term)list->num)
                       ((args:num->(term)list)
                       ((k:num->num) ((SUC:num->num) (n:num)))) <
                       (LENGTH:(term)list->num)
                       ((args:num->(term)list) ((k:num->num) (n:num))) \/
                       (LEX:(term->term->bool)->(term)list->(term)list->bool)
                       ((<<):term->term->bool)
                       ((args:num->(term)list)
                       ((k:num->num) ((SUC:num->num) (n:num))))
                       ((args:num->(term)list) ((k:num->num) (n:num))))
                  ==> (!(n:num) (fi:term).
                           (MEM:term->(term)list->bool) (fi:term)
                           ((args:num->(term)list)
                           ((k:num->num) ((SUC:num->num) (n:num))))
                           ==> (fi:term) <<
                               (Fn:num->(term)list->term) (f:num)
                               ((args:num->(term)list)
                               ((k:num->num) (n:num))))
                  ==> (F:bool) [112]
                  proof
                    assume !(n:num).
                               (LENGTH:(term)list->num)
                               ((args:num->(term)list)
                               ((k:num->num) ((SUC:num->num) (n:num)))) <
                               (LENGTH:(term)list->num)
                               ((args:num->(term)list)
                               ((k:num->num) (n:num))) \/
                               (LEX:(term->term->bool)->(term)list->(term)list->bool)
                               ((<<):term->term->bool)
                               ((args:num->(term)list)
                               ((k:num->num) ((SUC:num->num) (n:num))))
                               ((args:num->(term)list)
                               ((k:num->num) (n:num))) [113];
                    assume !(n:num) (fi:term).
                               (MEM:term->(term)list->bool) (fi:term)
                               ((args:num->(term)list)
                               ((k:num->num) ((SUC:num->num) (n:num))))
                               ==> (fi:term) <<
                                   (Fn:num->(term)list->term) (f:num)
                                   ((args:num->(term)list)
                                   ((k:num->num) (n:num))) [114];
                    !(n:num).
                        (LEX:(term->term->bool)->(term)list->(term)list->bool)
                        (\(s:term) (t:term).
                             (functions_term:term->num#num->bool)
                             (s:term) SUBSET
                             (A:num#num->bool) /\
                             (functions_term:term->num#num->bool)
                             (t:term) SUBSET
                             (A:num#num->bool) /\
                             (s:term) << (t:term))
                        ((args:num->(term)list)
                        ((k:num->num) ((SUC:num->num) (n:num))))
                        ((args:num->(term)list) ((k:num->num) (n:num))) [115]
                    proof
                      let n be num;
                      (LEX:(term->term->bool)->(term)list->(term)list->bool)
                      ((<<):term->term->bool)
                      ((args:num->(term)list)
                      ((k:num->num) ((SUC:num->num) (n:num))))
                      ((args:num->(term)list) ((k:num->num) (n:num))) [116]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [LT_REFL]),3,6,5,9,8,56,55,67,66,65,75,79,85,114,113;
                      (LEX:(term->term->bool)->(term)list->(term)list->bool)
                      ((<<):term->term->bool)
                      ((args:num->(term)list)
                      ((k:num->num) ((SUC:num->num) (n:num))))
                      ((args:num->(term)list) ((k:num->num) (n:num))) /\
                      (!(a:term).
                           (MEM:term->(term)list->bool) (a:term)
                           ((args:num->(term)list)
                           ((k:num->num) ((SUC:num->num) (n:num))))
                           ==> (functions_term:term->num#num->bool)
                               (a:term) SUBSET
                               (A:num#num->bool)) /\
                      (!(a:term).
                           (MEM:term->(term)list->bool) (a:term)
                           ((args:num->(term)list)
                           ((k:num->num) (n:num)))
                           ==> (functions_term:term->num#num->bool)
                               (a:term) SUBSET
                               (A:num#num->bool)) [117]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,5,9,8,56,55,67,66,65,75,79,85,114,113,116;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LEX_RESTRICT),3,6,5,9,8,56,55,67,66,65,75,79,85,114,113,117;
                    ~((!(n:num) (a:term).
                           (MEM:term->(term)list->bool) (a:term)
                           ((\(n:num).
                                 (args:num->(term)list)
                                 ((k:num->num) (n:num)))
                           (n:num))
                           ==> ~(NONWF:(term->term->bool)->term->bool)
                                (\(s:term) (t:term).
                                     (functions_term:term->num#num->bool)
                                     (s:term) SUBSET
                                     (A:num#num->bool) /\
                                     (functions_term:term->num#num->bool)
                                     (t:term) SUBSET
                                     (A:num#num->bool) /\
                                     (s:term) << (t:term))
                                (a:term)) /\
                      (!(n:num).
                           (LEX:(term->term->bool)->(term)list->(term)list->bool)
                           (\(s:term) (t:term).
                                (functions_term:term->num#num->bool)
                                (s:term) SUBSET
                                (A:num#num->bool) /\
                                (functions_term:term->num#num->bool)
                                (t:term) SUBSET
                                (A:num#num->bool) /\
                                (s:term) << (t:term))
                           ((\(n:num).
                                 (args:num->(term)list)
                                 ((k:num->num) (n:num)))
                           ((SUC:num->num) (n:num)))
                           ((\(n:num).
                                 (args:num->(term)list)
                                 ((k:num->num) (n:num)))
                           (n:num))))
                    ==> (F:bool) [118]
                      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [])),3,6,5,9,8,56,55,67,66,65,75,79,85,114,113,115;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MP_TAC
  (ISPECL
     [parse_term
        "(\\s t.\n                     functions_term s SUBSET A /\\\n                     functions_term t SUBSET A /\\\n                     s << t)";
     parse_term "\\n:num. (args:num->term list)(k n)"] WF_LEX_STRONG)),3,6,5,9,8,56,55,67,66,65,75,79,85,114,113,118;
                  ~((!(n:num) (fi:term).
                         (MEM:term->(term)list->bool) (fi:term)
                         ((args:num->(term)list)
                         ((k:num->num) ((SUC:num->num) (n:num))))
                         ==> (fi:term) <<
                             (Fn:num->(term)list->term) (f:num)
                             ((args:num->(term)list)
                             ((k:num->num) (n:num)))) /\
                    (!(n:num).
                         (LENGTH:(term)list->num)
                         ((args:num->(term)list)
                         ((k:num->num) ((SUC:num->num) (n:num)))) <
                         (LENGTH:(term)list->num)
                         ((args:num->(term)list)
                         ((k:num->num) (n:num))) \/
                         (LEX:(term->term->bool)->(term)list->(term)list->bool)
                         ((<<):term->term->bool)
                         ((args:num->(term)list)
                         ((k:num->num) ((SUC:num->num) (n:num))))
                         ((args:num->(term)list)
                         ((k:num->num) (n:num))))) [119]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (STRIP_TAC),3,6,5,9,8,56,55,67,66,65,75,79,85,112;
                  ~(!(n:num).
                        (!(fi:term).
                             (MEM:term->(term)list->bool) (fi:term)
                             ((args:num->(term)list)
                             ((k:num->num) ((SUC:num->num) (n:num))))
                             ==> (fi:term) <<
                                 (Fn:num->(term)list->term) (f:num)
                                 ((args:num->(term)list)
                                 ((k:num->num) (n:num)))) /\
                        ((LENGTH:(term)list->num)
                         ((args:num->(term)list)
                         ((k:num->num) ((SUC:num->num) (n:num)))) <
                         (LENGTH:(term)list->num)
                         ((args:num->(term)list)
                         ((k:num->num) (n:num))) \/
                         (LEX:(term->term->bool)->(term)list->(term)list->bool)
                         ((<<):term->term->bool)
                         ((args:num->(term)list)
                         ((k:num->num) ((SUC:num->num) (n:num))))
                         ((args:num->(term)list)
                         ((k:num->num) (n:num))))) [120]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_AND_THM]),3,6,5,9,8,56,55,67,66,65,75,79,85,119;
                  ~(!(n:num).
                        (?(gi:term).
                             (MEM:term->(term)list->bool) (gi:term)
                             ((args:num->(term)list)
                             ((k:num->num) (n:num))) /\
                             ((Fn:num->(term)list->term) (f:num)
                              ((args:num->(term)list)
                              ((k:num->num) ((SUC:num->num) (n:num)))) <<
                              (gi:term) \/
                              (Fn:num->(term)list->term) (f:num)
                              ((args:num->(term)list)
                              ((k:num->num) ((SUC:num->num) (n:num)))) =
                              (gi:term))) \/
                        (!(fi:term).
                             (MEM:term->(term)list->bool) (fi:term)
                             ((args:num->(term)list)
                             ((k:num->num) ((SUC:num->num) (n:num))))
                             ==> (fi:term) <<
                                 (Fn:num->(term)list->term) (f:num)
                                 ((args:num->(term)list)
                                 ((k:num->num) (n:num)))) /\
                        ((LENGTH:(term)list->num)
                         ((args:num->(term)list)
                         ((k:num->num) ((SUC:num->num) (n:num)))) <
                         (LENGTH:(term)list->num)
                         ((args:num->(term)list)
                         ((k:num->num) (n:num))) \/
                         (LEX:(term->term->bool)->(term)list->(term)list->bool)
                         ((<<):term->term->bool)
                         ((args:num->(term)list)
                         ((k:num->num) ((SUC:num->num) (n:num))))
                         ((args:num->(term)list)
                         ((k:num->num) (n:num))))) [121] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n a. ~(MEM a (args ((k:num->num) n)) /\\\n            (Fn f (args (k (SUC n))) << a \\/ (Fn f (args (k (SUC n))) = a)))")
  (fun th -> REWRITE_TAC [th])),3,6,5,9,8,56,55,67,66,65,75,79,85,86,120;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),3,6,5,9,8,56,55,67,66,65,75,79,85,121;
                ~(!(n:num).
                      (?(gi:term).
                           (MEM:term->(term)list->bool) (gi:term)
                           ((args:num->(term)list)
                           ((k:num->num) (n:num))) /\
                           ((Fn:num->(term)list->term) (f:num)
                            ((args:num->(term)list)
                            ((k:num->num) ((SUC:num->num) (n:num)))) <<
                            (gi:term) \/
                            (Fn:num->(term)list->term) (f:num)
                            ((args:num->(term)list)
                            ((k:num->num) ((SUC:num->num) (n:num)))) =
                            (gi:term))) \/
                      (!(fi:term).
                           (MEM:term->(term)list->bool) (fi:term)
                           ((args:num->(term)list)
                           ((k:num->num) ((SUC:num->num) (n:num))))
                           ==> (fi:term) <<
                               (Fn:num->(term)list->term) (f:num)
                               ((args:num->(term)list)
                               ((k:num->num) (n:num)))) /\
                      ((LENGTH:(term)list->num)
                       ((args:num->(term)list)
                       ((k:num->num) ((SUC:num->num) (n:num)))) <
                       (LENGTH:(term)list->num)
                       ((args:num->(term)list) ((k:num->num) (n:num))) \/
                       (LEX:(term->term->bool)->(term)list->(term)list->bool)
                       ((<<):term->term->bool)
                       ((args:num->(term)list)
                       ((k:num->num) ((SUC:num->num) (n:num))))
                       ((args:num->(term)list) ((k:num->num) (n:num))))) [122] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term "!a n:num. MEM a (args n) ==> functions_term a SUBSET A")
  ASSUME_TAC),3,6,5,9,8,56,55,67,66,65,75,79,83,84;
                ~(!(n:num).
                      (?(gi:term).
                           (MEM:term->(term)list->bool) (gi:term)
                           ((args:num->(term)list)
                           ((k:num->num) (n:num))) /\
                           ((Fn:num->(term)list->term) (f:num)
                            ((args:num->(term)list)
                            ((k:num->num) ((SUC:num->num) (n:num)))) <<
                            (gi:term) \/
                            (Fn:num->(term)list->term) (f:num)
                            ((args:num->(term)list)
                            ((k:num->num) ((SUC:num->num) (n:num)))) =
                            (gi:term))) \/
                      (!(fi:term).
                           (MEM:term->(term)list->bool) (fi:term)
                           ((args:num->(term)list)
                           ((k:num->num) ((SUC:num->num) (n:num))))
                           ==> (fi:term) <<
                               (Fn:num->(term)list->term) (f:num)
                               ((args:num->(term)list)
                               ((k:num->num) (n:num)))) /\
                      (((f:num) < (f:num) \/
                        (f:num) = (f:num) /\
                        (LENGTH:(term)list->num)
                        ((args:num->(term)list)
                        ((k:num->num) ((SUC:num->num) (n:num)))) <
                        (LENGTH:(term)list->num)
                        ((args:num->(term)list) ((k:num->num) (n:num)))) \/
                       (f:num) = (f:num) /\
                       (LEX:(term->term->bool)->(term)list->(term)list->bool)
                       ((<<):term->term->bool)
                       ((args:num->(term)list)
                       ((k:num->num) ((SUC:num->num) (n:num))))
                       ((args:num->(term)list) ((k:num->num) (n:num))))) [123]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [LT_REFL]),3,6,5,9,8,56,55,67,66,65,75,79,122;
                ~(!(n:num).
                      (Fn:num->(term)list->term) (f:num)
                      ((args:num->(term)list)
                      ((k:num->num) ((SUC:num->num) (n:num)))) <<
                      (Fn:num->(term)list->term) (f:num)
                      ((args:num->(term)list) ((k:num->num) (n:num)))) [124]
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [LPO_CASES]),3,6,5,9,8,56,55,67,66,65,75,79,123;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,6,5,9,8,56,55,67,66,65,75,79,124;
              (!(n:num).
                   (k:num->num) (n:num) <
                   (k:num->num) ((SUC:num->num) (n:num))
                   ==> (t:num->term)
                       ((k:num->num) ((SUC:num->num) (n:num))) <<
                       (t:num->term) ((k:num->num) (n:num)))
              ==> (F:bool) [125]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_ASSUM ((o) ASSUME_TAC (GEN_REWRITE_RULE I [SUBSEQ_SUC]))),3,6,5,9,8,56,55,67,66,65,75,78;
              (!(m:num) (n:num).
                   (m:num) < (n:num)
                   ==> (t:num->term) (n:num) << (t:num->term) (m:num))
              ==> (F:bool) [126]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  ((o) ((o) MP_TAC (GEN (parse_term "n:num")))
     (SPECL [parse_term "(k:num->num) n"; parse_term "k(SUC n):num"]))),3,6,5,9,8,56,55,67,66,65,75,125;
              (F:bool) [127]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!m n. m < n ==> t(n) << t(m)") MP_TAC),3,6,5,9,8,56,55,67,66,65,75,77,126;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),3,6,5,9,8,56,55,67,66,65,75,127;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "!m n. m <= n ==> t(n) << t(m) \\/ (t(n) = t(m))")
  ASSUME_TAC),3,6,5,9,8,56,55,67,66,65,73,74;
          ~(?(p1:num) (p2:num) (s:num->num).
                (subseq:(num->num)->bool) (s:num->num) /\
                (!(n:num).
                     (fn:num->num) ((s:num->num) (n:num)) = (p1:num)) /\
                (!(n:num).
                     (LENGTH:(term)list->num)
                     ((args:num->(term)list) ((s:num->num) (n:num))) =
                     (p2:num))) [128]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "f:num")
     (X_CHOOSE_THEN (parse_term "ar:num")
        (X_CHOOSE_THEN (parse_term "k:num->num") STRIP_ASSUME_TAC)))),3,6,5,9,8,56,55,64;
          (?(p1:num) (p2:num) (s:num->num).
               (subseq:(num->num)->bool) (s:num->num) /\
               (!(n:num).
                    (fn:num->num) ((s:num->num) (n:num)),
                    (LENGTH:(term)list->num)
                    ((args:num->(term)list) ((s:num->num) (n:num))) =
                    (p1:num),(p2:num)))
          ==> (F:bool) [129]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ; FORALL_AND_THM]),3,6,5,9,8,56,55,128;
          (?(far:num#num) (s:num->num).
               (subseq:(num->num)->bool) (s:num->num) /\
               (!(n:num).
                    (fn:num->num) ((s:num->num) (n:num)),
                    (LENGTH:(term)list->num)
                    ((args:num->(term)list) ((s:num->num) (n:num))) =
                    (far:num#num)))
          ==> (F:bool) [130]
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [EXISTS_PAIR_THM]),3,6,5,9,8,56,55,129;
        qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "?far:num#num s. subseq s /\\\n                    (!n:num. fn(s n),LENGTH(args(s n):term list) = far)")
  MP_TAC),3,6,5,9,8,56,55,63,130;
        ~(?(f:num->num) (args:num->(term)list).
              (!(n:num).
                   (t:num->term) (n:num) =
                   (Fn:num->(term)list->term) ((f:num->num) (n:num))
                   ((args:num->(term)list) (n:num))) /\
              (!(n:num) (x:term).
                   (MEM:term->(term)list->bool) (x:term)
                   ((args:num->(term)list) (n:num))
                   ==> ~(NONWF:(term->term->bool)->term->bool)
                        (\(s:term) (t:term).
                             (functions_term:term->num#num->bool)
                             (s:term) SUBSET
                             (A:num#num->bool) /\
                             (functions_term:term->num#num->bool)
                             (t:term) SUBSET
                             (A:num#num->bool) /\
                             (s:term) << (t:term))
                        (x:term))) [131]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "fn:num->num")
     (X_CHOOSE_THEN (parse_term "args:num->term list") STRIP_ASSUME_TAC))),3,6,5,9,8,54;
        (!(n:num).
             ?(f:num) (args:(term)list).
                 (t:num->term) (n:num) =
                 (Fn:num->(term)list->term) (f:num) (args:(term)list) /\
                 (ALL:(term->bool)->(term)list->bool)
                 (\(t:term).
                      ~(NONWF:(term->term->bool)->term->bool)
                       (\(s:term) (t:term).
                            (functions_term:term->num#num->bool)
                            (s:term) SUBSET
                            (A:num#num->bool) /\
                            (functions_term:term->num#num->bool)
                            (t:term) SUBSET
                            (A:num#num->bool) /\
                            (s:term) << (t:term))
                       (t:term))
                 (args:(term)list))
        ==> (F:bool) [132]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [SKOLEM_THM; FORALL_AND_THM; GSYM ALL_MEM]),3,6,5,9,8,131;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "!n:num. ?f args. (t(n) = Fn f args) /\\\n                      ALL (\\t. ~(NONWF(\\s t. functions_term(s) SUBSET A /\\\n                                             functions_term(t) SUBSET A /\\\n                                             s << t) t)) args")
  MP_TAC),3,6,5,9,8,10,132;
      ~((!(n:num).
             (functions_term:term->num#num->bool)
             ((t:num->term) ((SUC:num->num) (n:num))) SUBSET
             (A:num#num->bool)) /\
        (!(n:num).
             (functions_term:term->num#num->bool)
             ((t:num->term) (n:num)) SUBSET
             (A:num#num->bool)) /\
        (!(n:num).
             (t:num->term) ((SUC:num->num) (n:num)) <<
             (t:num->term) (n:num))) [133]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) STRIP_ASSUME_TAC CONJUNCT2)),3,6,5,7;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [FORALL_AND_THM]),3,6,5,133;
    ~(?(t:num->term).
          (!(n:num).
               (functions_term:term->num#num->bool)
               ((t:num->term) ((SUC:num->num) (n:num))) SUBSET
               (A:num#num->bool) /\
               (functions_term:term->num#num->bool)
               ((t:num->term) (n:num)) SUBSET
               (A:num#num->bool) /\
               (t:num->term) ((SUC:num->num) (n:num)) <<
               (t:num->term) (n:num)) /\
          (!(s:term).
               (NONWF:(term->term->bool)->term->bool)
               (\(s:term) (t:term).
                    (functions_term:term->num#num->bool) (s:term) SUBSET
                    (A:num#num->bool) /\
                    (functions_term:term->num#num->bool) (t:term) SUBSET
                    (A:num#num->bool) /\
                    (s:term) << (t:term))
               (s:term)
               ==> (termsize:term->num) ((t:num->term) 0) <=
                   (termsize:term->num) (s:term)) /\
          (!(n:num) (s:term).
               (NONWF:(term->term->bool)->term->bool)
               (\(s:term) (t:term).
                    (functions_term:term->num#num->bool) (s:term) SUBSET
                    (A:num#num->bool) /\
                    (functions_term:term->num#num->bool) (t:term) SUBSET
                    (A:num#num->bool) /\
                    (s:term) << (t:term))
               (s:term) /\
               (functions_term:term->num#num->bool) (s:term) SUBSET
               (A:num#num->bool) /\
               (functions_term:term->num#num->bool)
               ((t:num->term) (n:num)) SUBSET
               (A:num#num->bool) /\
               (s:term) << (t:num->term) (n:num)
               ==> (termsize:term->num)
                   ((t:num->term) ((SUC:num->num) (n:num))) <=
                   (termsize:term->num) (s:term))) [134] by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN
  (X_CHOOSE_THEN (parse_term "t:num->term")
     (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC))),3,4;
    ~(?(t:num->term).
          (!(n:num).
               (\(s:term) (t:term).
                    (functions_term:term->num#num->bool) (s:term) SUBSET
                    (A:num#num->bool) /\
                    (functions_term:term->num#num->bool) (t:term) SUBSET
                    (A:num#num->bool) /\
                    (s:term) << (t:term))
               ((t:num->term) ((SUC:num->num) (n:num)))
               ((t:num->term) (n:num))) /\
          (!(s:term).
               (NONWF:(term->term->bool)->term->bool)
               (\(s:term) (t:term).
                    (functions_term:term->num#num->bool) (s:term) SUBSET
                    (A:num#num->bool) /\
                    (functions_term:term->num#num->bool) (t:term) SUBSET
                    (A:num#num->bool) /\
                    (s:term) << (t:term))
               (s:term)
               ==> (termsize:term->num) ((t:num->term) 0) <=
                   (termsize:term->num) (s:term)) /\
          (!(n:num) (s:term).
               (NONWF:(term->term->bool)->term->bool)
               (\(s:term) (t:term).
                    (functions_term:term->num#num->bool) (s:term) SUBSET
                    (A:num#num->bool) /\
                    (functions_term:term->num#num->bool) (t:term) SUBSET
                    (A:num#num->bool) /\
                    (s:term) << (t:term))
               (s:term) /\
               (\(s:term) (t:term).
                    (functions_term:term->num#num->bool) (s:term) SUBSET
                    (A:num#num->bool) /\
                    (functions_term:term->num#num->bool) (t:term) SUBSET
                    (A:num#num->bool) /\
                    (s:term) << (t:term))
               (s:term)
               ((t:num->term) (n:num))
               ==> (termsize:term->num)
                   ((t:num->term) ((SUC:num->num) (n:num))) <=
                   (termsize:term->num) (s:term))) [135]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [])),3,134;
    ?(m:term->num).
        ~(?(t:num->term).
              (!(n:num).
                   (\(s:term) (t:term).
                        (functions_term:term->num#num->bool) (s:term) SUBSET
                        (A:num#num->bool) /\
                        (functions_term:term->num#num->bool) (t:term) SUBSET
                        (A:num#num->bool) /\
                        (s:term) << (t:term))
                   ((t:num->term) ((SUC:num->num) (n:num)))
                   ((t:num->term) (n:num))) /\
              (!(s:term).
                   (NONWF:(term->term->bool)->term->bool)
                   (\(s:term) (t:term).
                        (functions_term:term->num#num->bool) (s:term) SUBSET
                        (A:num#num->bool) /\
                        (functions_term:term->num#num->bool) (t:term) SUBSET
                        (A:num#num->bool) /\
                        (s:term) << (t:term))
                   (s:term)
                   ==> (m:term->num) ((t:num->term) 0) <=
                       (m:term->num) (s:term)) /\
              (!(n:num) (s:term).
                   (NONWF:(term->term->bool)->term->bool)
                   (\(s:term) (t:term).
                        (functions_term:term->num#num->bool) (s:term) SUBSET
                        (A:num#num->bool) /\
                        (functions_term:term->num#num->bool) (t:term) SUBSET
                        (A:num#num->bool) /\
                        (s:term) << (t:term))
                   (s:term) /\
                   (\(s:term) (t:term).
                        (functions_term:term->num#num->bool) (s:term) SUBSET
                        (A:num#num->bool) /\
                        (functions_term:term->num#num->bool) (t:term) SUBSET
                        (A:num#num->bool) /\
                        (s:term) << (t:term))
                   (s:term)
                   ((t:num->term) (n:num))
                   ==> (m:term->num)
                       ((t:num->term) ((SUC:num->num) (n:num))) <=
                       (m:term->num) (s:term))) [136]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (EXISTS_TAC (parse_term "termsize"))),3,135;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (GEN_ALL (snd (EQ_IMP_RULE (SPEC_ALL WF_MINIMAL_DCHAIN))))),3,136;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Converse subterm property (not really needed, in fact).                   *)
(* ------------------------------------------------------------------------- *)

let LPO_SUBTERM_NOT = Miz3_inline.prove
 (`!t s. s subterm t ==> ~(t << s)`,
  ("@binding:Logic/lpo.ml:772:4:LPO_SUBTERM_NOT:0", {miz|!(t:term) (s:term).
    (s:term) subterm (t:term) ==> ~((t:term) << (s:term)) [1] by MESON_TAC [LPO_SUBTERM; LPO_TRANS; LPO_REFL];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Completeness on ground terms.                                             *)
(* ------------------------------------------------------------------------- *)

let LEX_TOTAL = Miz3_inline.prove
 (`!fargs gargs.
        (LENGTH fargs = LENGTH gargs) /\
        (!fi gi. MEM fi fargs /\ MEM gi gargs
                 ==> fi << gi \/ gi << fi \/ (fi = gi))
        ==> LEX(<<) fargs gargs \/ LEX(<<) gargs fargs \/ (fargs = gargs)`,
  ("@binding:Logic/lpo.ml:780:4:LEX_TOTAL:0", {miz|!(fargs:(term)list) (gargs:(term)list).
    (LENGTH:(term)list->num) (fargs:(term)list) =
    (LENGTH:(term)list->num) (gargs:(term)list) /\
    (!(fi:term) (gi:term).
         (MEM:term->(term)list->bool) (fi:term) (fargs:(term)list) /\
         (MEM:term->(term)list->bool) (gi:term) (gargs:(term)list)
         ==> (fi:term) << (gi:term) \/
             (gi:term) << (fi:term) \/
             (fi:term) = (gi:term))
    ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
        ((<<):term->term->bool)
        (fargs:(term)list)
        (gargs:(term)list) \/
        (LEX:(term->term->bool)->(term)list->(term)list->bool)
        ((<<):term->term->bool)
        (gargs:(term)list)
        (fargs:(term)list) \/
        (fargs:(term)list) = (gargs:(term)list) [1]
proof
  !(gargs:(term)list).
      0 = (LENGTH:(term)list->num) (gargs:(term)list)
      ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
          ((<<):term->term->bool)
          (gargs:(term)list)
          [] \/
          [] = (gargs:(term)list) [2] by MESON_TAC [LENGTH_EQ_NIL];
  !(s:term) (ss:(term)list).
      (!(gargs:(term)list).
           (LENGTH:(term)list->num) (ss:(term)list) =
           (LENGTH:(term)list->num) (gargs:(term)list) /\
           (!(fi:term) (gi:term).
                (MEM:term->(term)list->bool) (fi:term) (ss:(term)list) /\
                (MEM:term->(term)list->bool) (gi:term)
                (gargs:(term)list)
                ==> (fi:term) << (gi:term) \/
                    (gi:term) << (fi:term) \/
                    (fi:term) = (gi:term))
           ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
               ((<<):term->term->bool)
               (ss:(term)list)
               (gargs:(term)list) \/
               (LEX:(term->term->bool)->(term)list->(term)list->bool)
               ((<<):term->term->bool)
               (gargs:(term)list)
               (ss:(term)list) \/
               (ss:(term)list) = (gargs:(term)list))
      ==> (!(gargs:(term)list).
               (SUC:num->num)
               ((LENGTH:(term)list->num) (ss:(term)list)) =
               (LENGTH:(term)list->num) (gargs:(term)list) /\
               (!(fi:term) (gi:term).
                    ((fi:term) = (s:term) \/
                     (MEM:term->(term)list->bool) (fi:term)
                     (ss:(term)list)) /\
                    (MEM:term->(term)list->bool) (gi:term)
                    (gargs:(term)list)
                    ==> (fi:term) << (gi:term) \/
                        (gi:term) << (fi:term) \/
                        (fi:term) = (gi:term))
               ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                   ((<<):term->term->bool)
                   ((CONS:term->(term)list->(term)list) (s:term)
                   (ss:(term)list))
                   (gargs:(term)list) \/
                   (LEX:(term->term->bool)->(term)list->(term)list->bool)
                   ((<<):term->term->bool)
                   (gargs:(term)list)
                   ((CONS:term->(term)list->(term)list) (s:term)
                   (ss:(term)list)) \/
                   (CONS:term->(term)list->(term)list) (s:term)
                   (ss:(term)list) =
                   (gargs:(term)list)) [3]
  proof
    let s be term;
    let ss be (term)list;
    (!(gargs:(term)list).
         (LENGTH:(term)list->num) (ss:(term)list) =
         (LENGTH:(term)list->num) (gargs:(term)list) /\
         (!(fi:term) (gi:term).
              (MEM:term->(term)list->bool) (fi:term) (ss:(term)list) /\
              (MEM:term->(term)list->bool) (gi:term) (gargs:(term)list)
              ==> (fi:term) << (gi:term) \/
                  (gi:term) << (fi:term) \/
                  (fi:term) = (gi:term))
         ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
             ((<<):term->term->bool)
             (ss:(term)list)
             (gargs:(term)list) \/
             (LEX:(term->term->bool)->(term)list->(term)list->bool)
             ((<<):term->term->bool)
             (gargs:(term)list)
             (ss:(term)list) \/
             (ss:(term)list) = (gargs:(term)list))
    ==> (!(gargs:(term)list).
             (SUC:num->num) ((LENGTH:(term)list->num) (ss:(term)list)) =
             (LENGTH:(term)list->num) (gargs:(term)list) /\
             (!(fi:term) (gi:term).
                  ((fi:term) = (s:term) \/
                   (MEM:term->(term)list->bool) (fi:term)
                   (ss:(term)list)) /\
                  (MEM:term->(term)list->bool) (gi:term)
                  (gargs:(term)list)
                  ==> (fi:term) << (gi:term) \/
                      (gi:term) << (fi:term) \/
                      (fi:term) = (gi:term))
             ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                 ((<<):term->term->bool)
                 ((CONS:term->(term)list->(term)list) (s:term)
                 (ss:(term)list))
                 (gargs:(term)list) \/
                 (LEX:(term->term->bool)->(term)list->(term)list->bool)
                 ((<<):term->term->bool)
                 (gargs:(term)list)
                 ((CONS:term->(term)list->(term)list) (s:term)
                 (ss:(term)list)) \/
                 (CONS:term->(term)list->(term)list) (s:term)
                 (ss:(term)list) =
                 (gargs:(term)list)) [4]
    proof
      assume !(gargs:(term)list).
                 (LENGTH:(term)list->num) (ss:(term)list) =
                 (LENGTH:(term)list->num) (gargs:(term)list) /\
                 (!(fi:term) (gi:term).
                      (MEM:term->(term)list->bool) (fi:term)
                      (ss:(term)list) /\
                      (MEM:term->(term)list->bool) (gi:term)
                      (gargs:(term)list)
                      ==> (fi:term) << (gi:term) \/
                          (gi:term) << (fi:term) \/
                          (fi:term) = (gi:term))
                 ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                     ((<<):term->term->bool)
                     (ss:(term)list)
                     (gargs:(term)list) \/
                     (LEX:(term->term->bool)->(term)list->(term)list->bool)
                     ((<<):term->term->bool)
                     (gargs:(term)list)
                     (ss:(term)list) \/
                     (ss:(term)list) = (gargs:(term)list) [5];
      !(t:term) (ts:(term)list).
          ((SUC:num->num) ((LENGTH:(term)list->num) (ss:(term)list)) =
           (LENGTH:(term)list->num) (ts:(term)list) /\
           (!(fi:term) (gi:term).
                ((fi:term) = (s:term) \/
                 (MEM:term->(term)list->bool) (fi:term) (ss:(term)list)) /\
                (MEM:term->(term)list->bool) (gi:term) (ts:(term)list)
                ==> (fi:term) << (gi:term) \/
                    (gi:term) << (fi:term) \/
                    (fi:term) = (gi:term))
           ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
               ((<<):term->term->bool)
               ((CONS:term->(term)list->(term)list) (s:term)
               (ss:(term)list))
               (ts:(term)list) \/
               (LEX:(term->term->bool)->(term)list->(term)list->bool)
               ((<<):term->term->bool)
               (ts:(term)list)
               ((CONS:term->(term)list->(term)list) (s:term)
               (ss:(term)list)) \/
               (CONS:term->(term)list->(term)list) (s:term)
               (ss:(term)list) =
               (ts:(term)list))
          ==> (SUC:num->num) ((LENGTH:(term)list->num) (ss:(term)list)) =
              (SUC:num->num) ((LENGTH:(term)list->num) (ts:(term)list)) /\
              (!(fi:term) (gi:term).
                   ((fi:term) = (s:term) \/
                    (MEM:term->(term)list->bool) (fi:term)
                    (ss:(term)list)) /\
                   ((gi:term) = (t:term) \/
                    (MEM:term->(term)list->bool) (gi:term)
                    (ts:(term)list))
                   ==> (fi:term) << (gi:term) \/
                       (gi:term) << (fi:term) \/
                       (fi:term) = (gi:term))
          ==> (if (s:term) << (t:term)
               then (LENGTH:(term)list->num) (ss:(term)list) =
                    (LENGTH:(term)list->num) (ts:(term)list)
               else (s:term) = (t:term) /\
                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                    ((<<):term->term->bool)
                    (ss:(term)list)
                    (ts:(term)list)) \/
              (if (t:term) << (s:term)
               then (LENGTH:(term)list->num) (ts:(term)list) =
                    (LENGTH:(term)list->num) (ss:(term)list)
               else (t:term) = (s:term) /\
                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                    ((<<):term->term->bool)
                    (ts:(term)list)
                    (ss:(term)list)) \/
              (CONS:term->(term)list->(term)list) (s:term)
              (ss:(term)list) =
              (CONS:term->(term)list->(term)list) (t:term)
              (ts:(term)list) [6]
      proof
        let t be term;
        let ts be (term)list;
        (!(fi:term) (gi:term).
             ((fi:term) = (s:term) \/
              (MEM:term->(term)list->bool) (fi:term) (ss:(term)list)) /\
             ((gi:term) = (t:term) \/
              (MEM:term->(term)list->bool) (gi:term) (ts:(term)list))
             ==> (fi:term) << (gi:term) \/
                 (gi:term) << (fi:term) \/
                 (fi:term) = (gi:term))
        ==> (LENGTH:(term)list->num) (ss:(term)list) =
            (LENGTH:(term)list->num) (ts:(term)list)
        ==> (if (s:term) << (t:term)
             then (T:bool)
             else (s:term) = (t:term) /\
                  (LEX:(term->term->bool)->(term)list->(term)list->bool)
                  ((<<):term->term->bool)
                  (ss:(term)list)
                  (ts:(term)list)) \/
            (if (t:term) << (s:term)
             then (T:bool)
             else (t:term) = (s:term) /\
                  (LEX:(term->term->bool)->(term)list->(term)list->bool)
                  ((<<):term->term->bool)
                  (ts:(term)list)
                  (ss:(term)list)) \/
            (CONS:term->(term)list->(term)list) (s:term)
            (ss:(term)list) =
            (CONS:term->(term)list->(term)list) (t:term)
            (ts:(term)list) [7]
        proof
          assume !(fi:term) (gi:term).
                     ((fi:term) = (s:term) \/
                      (MEM:term->(term)list->bool) (fi:term)
                      (ss:(term)list)) /\
                     ((gi:term) = (t:term) \/
                      (MEM:term->(term)list->bool) (gi:term)
                      (ts:(term)list))
                     ==> (fi:term) << (gi:term) \/
                         (gi:term) << (fi:term) \/
                         (fi:term) = (gi:term) [8];
          assume (LENGTH:(term)list->num) (ss:(term)list) =
                 (LENGTH:(term)list->num) (ts:(term)list) [9];
          (LENGTH:(term)list->num) (ss:(term)list) =
          (LENGTH:(term)list->num) (ts:(term)list) /\
          (!(fi:term) (gi:term).
               (MEM:term->(term)list->bool) (fi:term) (ss:(term)list) /\
               (MEM:term->(term)list->bool) (gi:term) (ts:(term)list)
               ==> (fi:term) << (gi:term) \/
                   (gi:term) << (fi:term) \/
                   (fi:term) = (gi:term)) [10]
            by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),9,8;
          ~((t:term) << (s:term))
          ==> ~((s:term) << (t:term))
          ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
              ((<<):term->term->bool)
              (ss:(term)list)
              (ts:(term)list) \/
              (LEX:(term->term->bool)->(term)list->(term)list->bool)
              ((<<):term->term->bool)
              (ts:(term)list)
              (ss:(term)list) \/
              (ss:(term)list) = (ts:(term)list)
          ==> (s:term) = (t:term) /\
              (LEX:(term->term->bool)->(term)list->(term)list->bool)
              ((<<):term->term->bool)
              (ss:(term)list)
              (ts:(term)list) \/
              (t:term) = (s:term) /\
              (LEX:(term->term->bool)->(term)list->(term)list->bool)
              ((<<):term->term->bool)
              (ts:(term)list)
              (ss:(term)list) \/
              (CONS:term->(term)list->(term)list) (s:term)
              (ss:(term)list) =
              (CONS:term->(term)list->(term)list) (t:term)
              (ts:(term)list) [11]
          proof
            assume ~((t:term) << (s:term)) [12];
            assume ~((s:term) << (t:term)) [13];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),9,8,13,12;
          (LEX:(term->term->bool)->(term)list->(term)list->bool)
          ((<<):term->term->bool)
          (ss:(term)list)
          (ts:(term)list) \/
          (LEX:(term->term->bool)->(term)list->(term)list->bool)
          ((<<):term->term->bool)
          (ts:(term)list)
          (ss:(term)list) \/
          (ss:(term)list) = (ts:(term)list)
          ==> (if (s:term) << (t:term)
               then (T:bool)
               else (s:term) = (t:term) /\
                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                    ((<<):term->term->bool)
                    (ss:(term)list)
                    (ts:(term)list)) \/
              (if (t:term) << (s:term)
               then (T:bool)
               else (t:term) = (s:term) /\
                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                    ((<<):term->term->bool)
                    (ts:(term)list)
                    (ss:(term)list)) \/
              (CONS:term->(term)list->(term)list) (s:term)
              (ss:(term)list) =
              (CONS:term->(term)list->(term)list) (t:term)
              (ts:(term)list) [14]
            by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT (then_ COND_CASES_TAC (ASM_REWRITE_TAC []))),9,8,11;
          ((LENGTH:(term)list->num) (ss:(term)list) =
           (LENGTH:(term)list->num) (ts:(term)list) /\
           (!(fi:term) (gi:term).
                (MEM:term->(term)list->bool) (fi:term) (ss:(term)list) /\
                (MEM:term->(term)list->bool) (gi:term) (ts:(term)list)
                ==> (fi:term) << (gi:term) \/
                    (gi:term) << (fi:term) \/
                    (fi:term) = (gi:term))
           ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
               ((<<):term->term->bool)
               (ss:(term)list)
               (ts:(term)list) \/
               (LEX:(term->term->bool)->(term)list->(term)list->bool)
               ((<<):term->term->bool)
               (ts:(term)list)
               (ss:(term)list) \/
               (ss:(term)list) = (ts:(term)list))
          ==> (if (s:term) << (t:term)
               then (T:bool)
               else (s:term) = (t:term) /\
                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                    ((<<):term->term->bool)
                    (ss:(term)list)
                    (ts:(term)list)) \/
              (if (t:term) << (s:term)
               then (T:bool)
               else (t:term) = (s:term) /\
                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                    ((<<):term->term->bool)
                    (ts:(term)list)
                    (ss:(term)list)) \/
              (CONS:term->(term)list->(term)list) (s:term)
              (ss:(term)list) =
              (CONS:term->(term)list->(term)list) (t:term)
              (ts:(term)list) [15]
            by MIZ3_HOL_BRANCHES [""; ""] 2 (ANTS_TAC),9,8,10,14;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "ts:term list")))),5,9,8,15;
        (LENGTH:(term)list->num) (ss:(term)list) =
        (LENGTH:(term)list->num) (ts:(term)list) /\
        (!(fi:term) (gi:term).
             ((fi:term) = (s:term) \/
              (MEM:term->(term)list->bool) (fi:term) (ss:(term)list)) /\
             ((gi:term) = (t:term) \/
              (MEM:term->(term)list->bool) (gi:term) (ts:(term)list))
             ==> (fi:term) << (gi:term) \/
                 (gi:term) << (fi:term) \/
                 (fi:term) = (gi:term))
        ==> (if (s:term) << (t:term)
             then (T:bool)
             else (s:term) = (t:term) /\
                  (LEX:(term->term->bool)->(term)list->(term)list->bool)
                  ((<<):term->term->bool)
                  (ss:(term)list)
                  (ts:(term)list)) \/
            (if (t:term) << (s:term)
             then (T:bool)
             else (t:term) = (s:term) /\
                  (LEX:(term->term->bool)->(term)list->(term)list->bool)
                  ((<<):term->term->bool)
                  (ts:(term)list)
                  (ss:(term)list)) \/
            (CONS:term->(term)list->(term)list) (s:term)
            (ss:(term)list) =
            (CONS:term->(term)list->(term)list) (t:term)
            (ts:(term)list) [16]
          by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),5,7;
        (SUC:num->num) ((LENGTH:(term)list->num) (ss:(term)list)) =
        (SUC:num->num) ((LENGTH:(term)list->num) (ts:(term)list)) /\
        (!(fi:term) (gi:term).
             ((fi:term) = (s:term) \/
              (MEM:term->(term)list->bool) (fi:term) (ss:(term)list)) /\
             ((gi:term) = (t:term) \/
              (MEM:term->(term)list->bool) (gi:term) (ts:(term)list))
             ==> (fi:term) << (gi:term) \/
                 (gi:term) << (fi:term) \/
                 (fi:term) = (gi:term))
        ==> (if (s:term) << (t:term)
             then (LENGTH:(term)list->num) (ss:(term)list) =
                  (LENGTH:(term)list->num) (ts:(term)list)
             else (s:term) = (t:term) /\
                  (LEX:(term->term->bool)->(term)list->(term)list->bool)
                  ((<<):term->term->bool)
                  (ss:(term)list)
                  (ts:(term)list)) \/
            (if (t:term) << (s:term)
             then (LENGTH:(term)list->num) (ts:(term)list) =
                  (LENGTH:(term)list->num) (ss:(term)list)
             else (t:term) = (s:term) /\
                  (LEX:(term->term->bool)->(term)list->(term)list->bool)
                  ((<<):term->term->bool)
                  (ts:(term)list)
                  (ss:(term)list)) \/
            (CONS:term->(term)list->(term)list) (s:term)
            (ss:(term)list) =
            (CONS:term->(term)list->(term)list) (t:term)
            (ts:(term)list) [17]
          by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [SUC_INJ]),5,16;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (K ALL_TAC)),5,17;
      !(a0:term) (a1:(term)list).
          ((SUC:num->num) ((LENGTH:(term)list->num) (ss:(term)list)) =
           (LENGTH:(term)list->num) (a1:(term)list) /\
           (!(fi:term) (gi:term).
                ((fi:term) = (s:term) \/
                 (MEM:term->(term)list->bool) (fi:term) (ss:(term)list)) /\
                (MEM:term->(term)list->bool) (gi:term) (a1:(term)list)
                ==> (fi:term) << (gi:term) \/
                    (gi:term) << (fi:term) \/
                    (fi:term) = (gi:term))
           ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
               ((<<):term->term->bool)
               ((CONS:term->(term)list->(term)list) (s:term)
               (ss:(term)list))
               (a1:(term)list) \/
               (LEX:(term->term->bool)->(term)list->(term)list->bool)
               ((<<):term->term->bool)
               (a1:(term)list)
               ((CONS:term->(term)list->(term)list) (s:term)
               (ss:(term)list)) \/
               (CONS:term->(term)list->(term)list) (s:term)
               (ss:(term)list) =
               (a1:(term)list))
          ==> (SUC:num->num) ((LENGTH:(term)list->num) (ss:(term)list)) =
              (SUC:num->num) ((LENGTH:(term)list->num) (a1:(term)list)) /\
              (!(fi:term) (gi:term).
                   ((fi:term) = (s:term) \/
                    (MEM:term->(term)list->bool) (fi:term)
                    (ss:(term)list)) /\
                   ((gi:term) = (a0:term) \/
                    (MEM:term->(term)list->bool) (gi:term)
                    (a1:(term)list))
                   ==> (fi:term) << (gi:term) \/
                       (gi:term) << (fi:term) \/
                       (fi:term) = (gi:term))
          ==> (if (s:term) << (a0:term)
               then (LENGTH:(term)list->num) (ss:(term)list) =
                    (LENGTH:(term)list->num) (a1:(term)list)
               else (s:term) = (a0:term) /\
                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                    ((<<):term->term->bool)
                    (ss:(term)list)
                    (a1:(term)list)) \/
              (if (a0:term) << (s:term)
               then (LENGTH:(term)list->num) (a1:(term)list) =
                    (LENGTH:(term)list->num) (ss:(term)list)
               else (a0:term) = (s:term) /\
                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                    ((<<):term->term->bool)
                    (a1:(term)list)
                    (ss:(term)list)) \/
              (CONS:term->(term)list->(term)list) (s:term)
              (ss:(term)list) =
              (CONS:term->(term)list->(term)list) (a0:term)
              (a1:(term)list) [18]
        by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC [parse_term "t:term"; parse_term "ts:term list"]),5,6;
      ((SUC:num->num) ((LENGTH:(term)list->num) (ss:(term)list)) =
       (LENGTH:(term)list->num) [] /\
       (!(fi:term) (gi:term).
            ((fi:term) = (s:term) \/
             (MEM:term->(term)list->bool) (fi:term) (ss:(term)list)) /\
            (MEM:term->(term)list->bool) (gi:term) []
            ==> (fi:term) << (gi:term) \/
                (gi:term) << (fi:term) \/
                (fi:term) = (gi:term))
       ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
           ((<<):term->term->bool)
           ((CONS:term->(term)list->(term)list) (s:term)
           (ss:(term)list))
           [] \/
           (LEX:(term->term->bool)->(term)list->(term)list->bool)
           ((<<):term->term->bool)
           []
           ((CONS:term->(term)list->(term)list) (s:term)
           (ss:(term)list)) \/
           (CONS:term->(term)list->(term)list) (s:term) (ss:(term)list) =
           []) /\
      (!(a0:term) (a1:(term)list).
           ((SUC:num->num) ((LENGTH:(term)list->num) (ss:(term)list)) =
            (LENGTH:(term)list->num) (a1:(term)list) /\
            (!(fi:term) (gi:term).
                 ((fi:term) = (s:term) \/
                  (MEM:term->(term)list->bool) (fi:term)
                  (ss:(term)list)) /\
                 (MEM:term->(term)list->bool) (gi:term) (a1:(term)list)
                 ==> (fi:term) << (gi:term) \/
                     (gi:term) << (fi:term) \/
                     (fi:term) = (gi:term))
            ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                ((<<):term->term->bool)
                ((CONS:term->(term)list->(term)list) (s:term)
                (ss:(term)list))
                (a1:(term)list) \/
                (LEX:(term->term->bool)->(term)list->(term)list->bool)
                ((<<):term->term->bool)
                (a1:(term)list)
                ((CONS:term->(term)list->(term)list) (s:term)
                (ss:(term)list)) \/
                (CONS:term->(term)list->(term)list) (s:term)
                (ss:(term)list) =
                (a1:(term)list))
           ==> (SUC:num->num)
               ((LENGTH:(term)list->num) (ss:(term)list)) =
               (LENGTH:(term)list->num)
               ((CONS:term->(term)list->(term)list) (a0:term)
               (a1:(term)list)) /\
               (!(fi:term) (gi:term).
                    ((fi:term) = (s:term) \/
                     (MEM:term->(term)list->bool) (fi:term)
                     (ss:(term)list)) /\
                    (MEM:term->(term)list->bool) (gi:term)
                    ((CONS:term->(term)list->(term)list) (a0:term)
                    (a1:(term)list))
                    ==> (fi:term) << (gi:term) \/
                        (gi:term) << (fi:term) \/
                        (fi:term) = (gi:term))
           ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
               ((<<):term->term->bool)
               ((CONS:term->(term)list->(term)list) (s:term)
               (ss:(term)list))
               ((CONS:term->(term)list->(term)list) (a0:term)
               (a1:(term)list)) \/
               (LEX:(term->term->bool)->(term)list->(term)list->bool)
               ((<<):term->term->bool)
               ((CONS:term->(term)list->(term)list) (a0:term)
               (a1:(term)list))
               ((CONS:term->(term)list->(term)list) (s:term)
               (ss:(term)list)) \/
               (CONS:term->(term)list->(term)list) (s:term)
               (ss:(term)list) =
               (CONS:term->(term)list->(term)list) (a0:term)
               (a1:(term)list)) [19]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LEX; MEM; LENGTH; NOT_SUC]),5,18;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC list_INDUCT),5,19;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),4;
  !(a0:term) (a1:(term)list).
      (!(gargs:(term)list).
           (LENGTH:(term)list->num) (a1:(term)list) =
           (LENGTH:(term)list->num) (gargs:(term)list) /\
           (!(fi:term) (gi:term).
                (MEM:term->(term)list->bool) (fi:term) (a1:(term)list) /\
                (MEM:term->(term)list->bool) (gi:term)
                (gargs:(term)list)
                ==> (fi:term) << (gi:term) \/
                    (gi:term) << (fi:term) \/
                    (fi:term) = (gi:term))
           ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
               ((<<):term->term->bool)
               (a1:(term)list)
               (gargs:(term)list) \/
               (LEX:(term->term->bool)->(term)list->(term)list->bool)
               ((<<):term->term->bool)
               (gargs:(term)list)
               (a1:(term)list) \/
               (a1:(term)list) = (gargs:(term)list))
      ==> (!(gargs:(term)list).
               (SUC:num->num)
               ((LENGTH:(term)list->num) (a1:(term)list)) =
               (LENGTH:(term)list->num) (gargs:(term)list) /\
               (!(fi:term) (gi:term).
                    ((fi:term) = (a0:term) \/
                     (MEM:term->(term)list->bool) (fi:term)
                     (a1:(term)list)) /\
                    (MEM:term->(term)list->bool) (gi:term)
                    (gargs:(term)list)
                    ==> (fi:term) << (gi:term) \/
                        (gi:term) << (fi:term) \/
                        (fi:term) = (gi:term))
               ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                   ((<<):term->term->bool)
                   ((CONS:term->(term)list->(term)list) (a0:term)
                   (a1:(term)list))
                   (gargs:(term)list) \/
                   (LEX:(term->term->bool)->(term)list->(term)list->bool)
                   ((<<):term->term->bool)
                   (gargs:(term)list)
                   ((CONS:term->(term)list->(term)list) (a0:term)
                   (a1:(term)list)) \/
                   (CONS:term->(term)list->(term)list) (a0:term)
                   (a1:(term)list) =
                   (gargs:(term)list)) [20]
    by MIZ3_HOL_BRANCHES [] 1 (MAP_EVERY X_GEN_TAC [parse_term "s:term"; parse_term "ss:term list"]),3;
  (!(gargs:(term)list).
       0 = (LENGTH:(term)list->num) (gargs:(term)list)
       ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
           ((<<):term->term->bool)
           (gargs:(term)list)
           [] \/
           [] = (gargs:(term)list)) /\
  (!(a0:term) (a1:(term)list).
       (!(gargs:(term)list).
            (LENGTH:(term)list->num) (a1:(term)list) =
            (LENGTH:(term)list->num) (gargs:(term)list) /\
            (!(fi:term) (gi:term).
                 (MEM:term->(term)list->bool) (fi:term) (a1:(term)list) /\
                 (MEM:term->(term)list->bool) (gi:term)
                 (gargs:(term)list)
                 ==> (fi:term) << (gi:term) \/
                     (gi:term) << (fi:term) \/
                     (fi:term) = (gi:term))
            ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                ((<<):term->term->bool)
                (a1:(term)list)
                (gargs:(term)list) \/
                (LEX:(term->term->bool)->(term)list->(term)list->bool)
                ((<<):term->term->bool)
                (gargs:(term)list)
                (a1:(term)list) \/
                (a1:(term)list) = (gargs:(term)list))
       ==> (!(gargs:(term)list).
                (SUC:num->num)
                ((LENGTH:(term)list->num) (a1:(term)list)) =
                (LENGTH:(term)list->num) (gargs:(term)list) /\
                (!(fi:term) (gi:term).
                     ((fi:term) = (a0:term) \/
                      (MEM:term->(term)list->bool) (fi:term)
                      (a1:(term)list)) /\
                     (MEM:term->(term)list->bool) (gi:term)
                     (gargs:(term)list)
                     ==> (fi:term) << (gi:term) \/
                         (gi:term) << (fi:term) \/
                         (fi:term) = (gi:term))
                ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                    ((<<):term->term->bool)
                    ((CONS:term->(term)list->(term)list) (a0:term)
                    (a1:(term)list))
                    (gargs:(term)list) \/
                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                    ((<<):term->term->bool)
                    (gargs:(term)list)
                    ((CONS:term->(term)list->(term)list) (a0:term)
                    (a1:(term)list)) \/
                    (CONS:term->(term)list->(term)list) (a0:term)
                    (a1:(term)list) =
                    (gargs:(term)list))) [21]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),2,20;
  (!(gargs:(term)list).
       (LENGTH:(term)list->num) [] =
       (LENGTH:(term)list->num) (gargs:(term)list) /\
       (!(fi:term) (gi:term).
            (MEM:term->(term)list->bool) (fi:term) [] /\
            (MEM:term->(term)list->bool) (gi:term) (gargs:(term)list)
            ==> (fi:term) << (gi:term) \/
                (gi:term) << (fi:term) \/
                (fi:term) = (gi:term))
       ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
           ((<<):term->term->bool)
           []
           (gargs:(term)list) \/
           (LEX:(term->term->bool)->(term)list->(term)list->bool)
           ((<<):term->term->bool)
           (gargs:(term)list)
           [] \/
           [] = (gargs:(term)list)) /\
  (!(a0:term) (a1:(term)list).
       (!(gargs:(term)list).
            (LENGTH:(term)list->num) (a1:(term)list) =
            (LENGTH:(term)list->num) (gargs:(term)list) /\
            (!(fi:term) (gi:term).
                 (MEM:term->(term)list->bool) (fi:term) (a1:(term)list) /\
                 (MEM:term->(term)list->bool) (gi:term)
                 (gargs:(term)list)
                 ==> (fi:term) << (gi:term) \/
                     (gi:term) << (fi:term) \/
                     (fi:term) = (gi:term))
            ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                ((<<):term->term->bool)
                (a1:(term)list)
                (gargs:(term)list) \/
                (LEX:(term->term->bool)->(term)list->(term)list->bool)
                ((<<):term->term->bool)
                (gargs:(term)list)
                (a1:(term)list) \/
                (a1:(term)list) = (gargs:(term)list))
       ==> (!(gargs:(term)list).
                (LENGTH:(term)list->num)
                ((CONS:term->(term)list->(term)list) (a0:term)
                (a1:(term)list)) =
                (LENGTH:(term)list->num) (gargs:(term)list) /\
                (!(fi:term) (gi:term).
                     (MEM:term->(term)list->bool) (fi:term)
                     ((CONS:term->(term)list->(term)list) (a0:term)
                     (a1:(term)list)) /\
                     (MEM:term->(term)list->bool) (gi:term)
                     (gargs:(term)list)
                     ==> (fi:term) << (gi:term) \/
                         (gi:term) << (fi:term) \/
                         (fi:term) = (gi:term))
                ==> (LEX:(term->term->bool)->(term)list->(term)list->bool)
                    ((<<):term->term->bool)
                    ((CONS:term->(term)list->(term)list) (a0:term)
                    (a1:(term)list))
                    (gargs:(term)list) \/
                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                    ((<<):term->term->bool)
                    (gargs:(term)list)
                    ((CONS:term->(term)list->(term)list) (a0:term)
                    (a1:(term)list)) \/
                    (CONS:term->(term)list->(term)list) (a0:term)
                    (a1:(term)list) =
                    (gargs:(term)list))) [22]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LEX; MEM; LENGTH; NOT_SUC]),21;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC list_INDUCT),22;
|miz}));;

let LPO_GROUND_COMPLETE = Miz3_inline.prove
 (`!s t. (FVT(s) = {}) /\ (FVT(t) = {}) ==> s << t \/ t << s \/ (s = t)`,
  ("@binding:Logic/lpo.ml:797:4:LPO_GROUND_COMPLETE:0", {miz|!(s:term) (t:term).
    (FVT:term->num->bool) (s:term) = {} /\
    (FVT:term->num->bool) (t:term) = {}
    ==> (s:term) << (t:term) \/
        (t:term) << (s:term) \/
        (s:term) = (t:term) [1]
proof
  !(n:num).
      (!(m:num).
           (m:num) < (n:num)
           ==> (!(s:term) (t:term).
                    (termsize:term->num) (s:term) +
                    (termsize:term->num) (t:term) =
                    (m:num) /\
                    (FVT:term->num->bool) (s:term) = {} /\
                    (FVT:term->num->bool) (t:term) = {}
                    ==> (s:term) << (t:term) \/
                        (t:term) << (s:term) \/
                        (s:term) = (t:term)))
      ==> (!(s:term) (t:term).
               (termsize:term->num) (s:term) +
               (termsize:term->num) (t:term) =
               (n:num) /\
               (FVT:term->num->bool) (s:term) = {} /\
               (FVT:term->num->bool) (t:term) = {}
               ==> (s:term) << (t:term) \/
                   (t:term) << (s:term) \/
                   (s:term) = (t:term)) [2]
  proof
    let n be num;
    (!(m:num).
         (m:num) < (n:num)
         ==> (!(s:term) (t:term).
                  (termsize:term->num) (s:term) +
                  (termsize:term->num) (t:term) =
                  (m:num) /\
                  (FVT:term->num->bool) (s:term) = {} /\
                  (FVT:term->num->bool) (t:term) = {}
                  ==> (s:term) << (t:term) \/
                      (t:term) << (s:term) \/
                      (s:term) = (t:term)))
    ==> (!(s:term) (t:term).
             (termsize:term->num) (s:term) +
             (termsize:term->num) (t:term) =
             (n:num) /\
             (FVT:term->num->bool) (s:term) = {} /\
             (FVT:term->num->bool) (t:term) = {}
             ==> (s:term) << (t:term) \/
                 (t:term) << (s:term) \/
                 (s:term) = (t:term)) [3]
    proof
      assume !(m:num).
                 (m:num) < (n:num)
                 ==> (!(s:term) (t:term).
                          (termsize:term->num) (s:term) +
                          (termsize:term->num) (t:term) =
                          (m:num) /\
                          (FVT:term->num->bool) (s:term) = {} /\
                          (FVT:term->num->bool) (t:term) = {}
                          ==> (s:term) << (t:term) \/
                              (t:term) << (s:term) \/
                              (s:term) = (t:term)) [4];
      !(v:num) (t:term).
          (termsize:term->num) ((V:num->term) (v:num)) +
          (termsize:term->num) (t:term) =
          (n:num) /\
          (!(x:num). ~((x:num) = (v:num))) /\
          (!(x:num). ~((x:num) IN (FVT:term->num->bool) (t:term)))
          ==> (V:num->term) (v:num) << (t:term) \/
              (t:term) << (V:num->term) (v:num) \/
              (V:num->term) (v:num) = (t:term) [5]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),4;
      !(v:num) (t:term).
          (termsize:term->num) ((V:num->term) (v:num)) +
          (termsize:term->num) (t:term) =
          (n:num) /\
          (FVT:term->num->bool) ((V:num->term) (v:num)) = {} /\
          (FVT:term->num->bool) (t:term) = {}
          ==> (V:num->term) (v:num) << (t:term) \/
              (t:term) << (V:num->term) (v:num) \/
              (V:num->term) (v:num) = (t:term) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FVT; EXTENSION; IN_SING; NOT_IN_EMPTY]),4,5;
      !(f:num) (fargs:(term)list).
          (ALL:(term->bool)->(term)list->bool)
          (\(s:term).
               !(t:term).
                   (termsize:term->num) (s:term) +
                   (termsize:term->num) (t:term) =
                   (n:num) /\
                   (FVT:term->num->bool) (s:term) = {} /\
                   (FVT:term->num->bool) (t:term) = {}
                   ==> (s:term) << (t:term) \/
                       (t:term) << (s:term) \/
                       (s:term) = (t:term))
          (fargs:(term)list)
          ==> (!(t:term).
                   (termsize:term->num)
                   ((Fn:num->(term)list->term) (f:num)
                   (fargs:(term)list)) +
                   (termsize:term->num) (t:term) =
                   (n:num) /\
                   (FVT:term->num->bool)
                   ((Fn:num->(term)list->term) (f:num)
                   (fargs:(term)list)) =
                   {} /\
                   (FVT:term->num->bool) (t:term) = {}
                   ==> (Fn:num->(term)list->term) (f:num)
                       (fargs:(term)list) <<
                       (t:term) \/
                       (t:term) <<
                       (Fn:num->(term)list->term) (f:num)
                       (fargs:(term)list) \/
                       (Fn:num->(term)list->term) (f:num)
                       (fargs:(term)list) =
                       (t:term)) [7]
      proof
        let f be num;
        let fargs be (term)list;
        !(v:num).
            (termsize:term->num)
            ((Fn:num->(term)list->term) (f:num) (fargs:(term)list)) +
            (termsize:term->num) ((V:num->term) (v:num)) =
            (n:num) /\
            (!(x:num).
                 ~((x:num) IN
                   (LIST_UNION:(num->bool)list->num->bool)
                   ((MAP:(term->num->bool)->(term)list->(num->bool)list)
                    (FVT:term->num->bool)
                   (fargs:(term)list)))) /\
            (!(x:num). ~((x:num) = (v:num)))
            ==> (Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
                (V:num->term) (v:num) \/
                (V:num->term) (v:num) <<
                (Fn:num->(term)list->term) (f:num) (fargs:(term)list) \/
                (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
                (V:num->term) (v:num) [8]
          by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),4;
        !(v:num).
            (termsize:term->num)
            ((Fn:num->(term)list->term) (f:num) (fargs:(term)list)) +
            (termsize:term->num) ((V:num->term) (v:num)) =
            (n:num) /\
            (FVT:term->num->bool)
            ((Fn:num->(term)list->term) (f:num) (fargs:(term)list)) =
            {} /\
            (FVT:term->num->bool) ((V:num->term) (v:num)) = {}
            ==> (Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
                (V:num->term) (v:num) \/
                (V:num->term) (v:num) <<
                (Fn:num->(term)list->term) (f:num) (fargs:(term)list) \/
                (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
                (V:num->term) (v:num) [9]
          by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FVT; EXTENSION; IN_SING; NOT_IN_EMPTY]),4,8;
        !(g:num) (gargs:(term)list).
            (ALL:(term->bool)->(term)list->bool)
            (\(t:term).
                 (termsize:term->num)
                 ((Fn:num->(term)list->term) (f:num)
                 (fargs:(term)list)) +
                 (termsize:term->num) (t:term) =
                 (n:num) /\
                 (FVT:term->num->bool)
                 ((Fn:num->(term)list->term) (f:num)
                 (fargs:(term)list)) =
                 {} /\
                 (FVT:term->num->bool) (t:term) = {}
                 ==> (Fn:num->(term)list->term) (f:num)
                     (fargs:(term)list) <<
                     (t:term) \/
                     (t:term) <<
                     (Fn:num->(term)list->term) (f:num)
                     (fargs:(term)list) \/
                     (Fn:num->(term)list->term) (f:num)
                     (fargs:(term)list) =
                     (t:term))
            (gargs:(term)list)
            ==> (termsize:term->num)
                ((Fn:num->(term)list->term) (f:num) (fargs:(term)list)) +
                (termsize:term->num)
                ((Fn:num->(term)list->term) (g:num) (gargs:(term)list)) =
                (n:num) /\
                (FVT:term->num->bool)
                ((Fn:num->(term)list->term) (f:num) (fargs:(term)list)) =
                {} /\
                (FVT:term->num->bool)
                ((Fn:num->(term)list->term) (g:num) (gargs:(term)list)) =
                {}
            ==> (Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
                (Fn:num->(term)list->term) (g:num) (gargs:(term)list) \/
                (Fn:num->(term)list->term) (g:num) (gargs:(term)list) <<
                (Fn:num->(term)list->term) (f:num) (fargs:(term)list) \/
                (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
                (Fn:num->(term)list->term) (g:num) (gargs:(term)list) [10]
        proof
          let g be num;
          let gargs be (term)list;
          (FVT:term->num->bool)
          ((Fn:num->(term)list->term) (g:num) (gargs:(term)list)) =
          {}
          ==> (FVT:term->num->bool)
              ((Fn:num->(term)list->term) (f:num) (fargs:(term)list)) =
              {}
          ==> (termsize:term->num)
              ((Fn:num->(term)list->term) (f:num) (fargs:(term)list)) +
              (termsize:term->num)
              ((Fn:num->(term)list->term) (g:num) (gargs:(term)list)) =
              (n:num)
          ==> (Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
              (Fn:num->(term)list->term) (g:num) (gargs:(term)list) \/
              (Fn:num->(term)list->term) (g:num) (gargs:(term)list) <<
              (Fn:num->(term)list->term) (f:num) (fargs:(term)list) \/
              (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
              (Fn:num->(term)list->term) (g:num) (gargs:(term)list) [11]
          proof
            assume (FVT:term->num->bool)
                   ((Fn:num->(term)list->term) (g:num)
                   (gargs:(term)list)) =
                   {} [12];
            assume (FVT:term->num->bool)
                   ((Fn:num->(term)list->term) (f:num)
                   (fargs:(term)list)) =
                   {} [13];
            assume (termsize:term->num)
                   ((Fn:num->(term)list->term) (f:num)
                   (fargs:(term)list)) +
                   (termsize:term->num)
                   ((Fn:num->(term)list->term) (g:num)
                   (gargs:(term)list)) =
                   (n:num) [14];
            (FVT:term->num->bool)
            ((Fn:num->(term)list->term) (g:num) (gargs:(term)list)) =
            {}
            ==> (FVT:term->num->bool)
                ((Fn:num->(term)list->term) (f:num) (fargs:(term)list)) =
                {}
            ==> (!(m:num).
                     (m:num) <
                     (termsize:term->num)
                     ((Fn:num->(term)list->term) (f:num)
                     (fargs:(term)list)) +
                     (termsize:term->num)
                     ((Fn:num->(term)list->term) (g:num)
                     (gargs:(term)list))
                     ==> (!(s:term) (t:term).
                              (termsize:term->num) (s:term) +
                              (termsize:term->num) (t:term) =
                              (m:num) /\
                              (FVT:term->num->bool) (s:term) = {} /\
                              (FVT:term->num->bool) (t:term) = {}
                              ==> (s:term) << (t:term) \/
                                  (t:term) << (s:term) \/
                                  (s:term) = (t:term)))
            ==> (!(fi:term).
                     (MEM:term->(term)list->bool) (fi:term)
                     (fargs:(term)list)
                     ==> (fi:term) <<
                         (Fn:num->(term)list->term) (g:num)
                         (gargs:(term)list) \/
                         (Fn:num->(term)list->term) (g:num)
                         (gargs:(term)list) <<
                         (fi:term) \/
                         (fi:term) =
                         (Fn:num->(term)list->term) (g:num)
                         (gargs:(term)list)) /\
                (!(gi:term).
                     (MEM:term->(term)list->bool) (gi:term)
                     (gargs:(term)list)
                     ==> (gi:term) <<
                         (Fn:num->(term)list->term) (f:num)
                         (fargs:(term)list) \/
                         (Fn:num->(term)list->term) (f:num)
                         (fargs:(term)list) <<
                         (gi:term) \/
                         (gi:term) =
                         (Fn:num->(term)list->term) (f:num)
                         (fargs:(term)list)) /\
                (!(fi:term) (gi:term).
                     (MEM:term->(term)list->bool) (fi:term)
                     (fargs:(term)list) /\
                     (MEM:term->(term)list->bool) (gi:term)
                     (gargs:(term)list)
                     ==> (fi:term) << (gi:term) \/
                         (gi:term) << (fi:term) \/
                         (fi:term) = (gi:term)) [15]
            proof
              assume (FVT:term->num->bool)
                     ((Fn:num->(term)list->term) (g:num)
                     (gargs:(term)list)) =
                     {} [16];
              assume (FVT:term->num->bool)
                     ((Fn:num->(term)list->term) (f:num)
                     (fargs:(term)list)) =
                     {} [17];
              assume !(m:num).
                         (m:num) <
                         (termsize:term->num)
                         ((Fn:num->(term)list->term) (f:num)
                         (fargs:(term)list)) +
                         (termsize:term->num)
                         ((Fn:num->(term)list->term) (g:num)
                         (gargs:(term)list))
                         ==> (!(s:term) (t:term).
                                  (termsize:term->num) (s:term) +
                                  (termsize:term->num) (t:term) =
                                  (m:num) /\
                                  (FVT:term->num->bool) (s:term) = {} /\
                                  (FVT:term->num->bool) (t:term) = {}
                                  ==> (s:term) << (t:term) \/
                                      (t:term) << (s:term) \/
                                      (s:term) = (t:term)) [18];
              (FVT:term->num->bool)
              ((Fn:num->(term)list->term) (g:num) (gargs:(term)list)) =
              {}
              ==> (FVT:term->num->bool)
                  ((Fn:num->(term)list->term) (f:num)
                  (fargs:(term)list)) =
                  {}
              ==> (!(m:num) (s:term) (t:term).
                       (m:num) <
                       (termsize:term->num)
                       ((Fn:num->(term)list->term) (f:num)
                       (fargs:(term)list)) +
                       (termsize:term->num)
                       ((Fn:num->(term)list->term) (g:num)
                       (gargs:(term)list)) /\
                       (termsize:term->num) (s:term) +
                       (termsize:term->num) (t:term) =
                       (m:num) /\
                       (FVT:term->num->bool) (s:term) = {} /\
                       (FVT:term->num->bool) (t:term) = {}
                       ==> (s:term) << (t:term) \/
                           (t:term) << (s:term) \/
                           (s:term) = (t:term))
              ==> (!(fi:term).
                       (MEM:term->(term)list->bool) (fi:term)
                       (fargs:(term)list)
                       ==> (fi:term) <<
                           (Fn:num->(term)list->term) (g:num)
                           (gargs:(term)list) \/
                           (Fn:num->(term)list->term) (g:num)
                           (gargs:(term)list) <<
                           (fi:term) \/
                           (fi:term) =
                           (Fn:num->(term)list->term) (g:num)
                           (gargs:(term)list)) /\
                  (!(gi:term).
                       (MEM:term->(term)list->bool) (gi:term)
                       (gargs:(term)list)
                       ==> (gi:term) <<
                           (Fn:num->(term)list->term) (f:num)
                           (fargs:(term)list) \/
                           (Fn:num->(term)list->term) (f:num)
                           (fargs:(term)list) <<
                           (gi:term) \/
                           (gi:term) =
                           (Fn:num->(term)list->term) (f:num)
                           (fargs:(term)list)) /\
                  (!(fi:term) (gi:term).
                       (MEM:term->(term)list->bool) (fi:term)
                       (fargs:(term)list) /\
                       (MEM:term->(term)list->bool) (gi:term)
                       (gargs:(term)list)
                       ==> (fi:term) << (gi:term) \/
                           (gi:term) << (fi:term) \/
                           (fi:term) = (gi:term)) [19]
              proof
                assume (FVT:term->num->bool)
                       ((Fn:num->(term)list->term) (g:num)
                       (gargs:(term)list)) =
                       {} [20];
                assume (FVT:term->num->bool)
                       ((Fn:num->(term)list->term) (f:num)
                       (fargs:(term)list)) =
                       {} [21];
                assume !(m:num) (s:term) (t:term).
                           (m:num) <
                           (termsize:term->num)
                           ((Fn:num->(term)list->term) (f:num)
                           (fargs:(term)list)) +
                           (termsize:term->num)
                           ((Fn:num->(term)list->term) (g:num)
                           (gargs:(term)list)) /\
                           (termsize:term->num) (s:term) +
                           (termsize:term->num) (t:term) =
                           (m:num) /\
                           (FVT:term->num->bool) (s:term) = {} /\
                           (FVT:term->num->bool) (t:term) = {}
                           ==> (s:term) << (t:term) \/
                               (t:term) << (s:term) \/
                               (s:term) = (t:term) [22];
                !(fi:term).
                    (MEM:term->(term)list->bool) (fi:term)
                    (fargs:(term)list)
                    ==> (fi:term) <<
                        (Fn:num->(term)list->term) (g:num)
                        (gargs:(term)list) \/
                        (Fn:num->(term)list->term) (g:num)
                        (gargs:(term)list) <<
                        (fi:term) \/
                        (fi:term) =
                        (Fn:num->(term)list->term) (g:num)
                        (gargs:(term)list) [23]
                proof
                  let fi be term;
                  assume (MEM:term->(term)list->bool) (fi:term)
                         (fargs:(term)list) [24];
                  (FVT:term->num->bool) (fi:term) = {} [25]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [FVT_FUN_EMPTY]),22,21,20,24;
                  (termsize:term->num) (fi:term) +
                  (termsize:term->num)
                  ((Fn:num->(term)list->term) (g:num)
                  (gargs:(term)list)) <
                  (termsize:term->num)
                  ((Fn:num->(term)list->term) (f:num)
                  (fargs:(term)list)) +
                  (termsize:term->num)
                  ((Fn:num->(term)list->term) (g:num)
                  (gargs:(term)list)) /\
                  (FVT:term->num->bool) (fi:term) = {} /\
                  (FVT:term->num->bool)
                  ((Fn:num->(term)list->term) (g:num)
                  (gargs:(term)list)) =
                  {} [26] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [LT_ADD_LCANCEL;
  LT_ADD_RCANCEL;
  DESCENDANT_SMALLER;
  ARITH_RULE (parse_term "a + b < b + c <=> a < c");
  LT_ADD2]),22,21,20,24,25;
                  ?(m:num).
                      (termsize:term->num) (fi:term) +
                      (termsize:term->num)
                      ((Fn:num->(term)list->term) (g:num)
                      (gargs:(term)list)) =
                      (m:num) /\
                      (m:num) <
                      (termsize:term->num)
                      ((Fn:num->(term)list->term) (f:num)
                      (fargs:(term)list)) +
                      (termsize:term->num)
                      ((Fn:num->(term)list->term) (g:num)
                      (gargs:(term)list)) /\
                      (FVT:term->num->bool) (fi:term) = {} /\
                      (FVT:term->num->bool)
                      ((Fn:num->(term)list->term) (g:num)
                      (gargs:(term)list)) =
                      {} [27]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM1]),22,21,20,24,26;
                  ?(m:num).
                      (m:num) <
                      (termsize:term->num)
                      ((Fn:num->(term)list->term) (f:num)
                      (fargs:(term)list)) +
                      (termsize:term->num)
                      ((Fn:num->(term)list->term) (g:num)
                      (gargs:(term)list)) /\
                      (termsize:term->num) (fi:term) +
                      (termsize:term->num)
                      ((Fn:num->(term)list->term) (g:num)
                      (gargs:(term)list)) =
                      (m:num) /\
                      (FVT:term->num->bool) (fi:term) = {} /\
                      (FVT:term->num->bool)
                      ((Fn:num->(term)list->term) (g:num)
                      (gargs:(term)list)) =
                      {} [28]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "a /\\ b /\\ c /\\ d <=> b /\\ a /\\ c /\\ d")]),22,21,20,24,27;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),22,21,20,24,28;
                !(gi:term).
                    (MEM:term->(term)list->bool) (gi:term)
                    (gargs:(term)list)
                    ==> (gi:term) <<
                        (Fn:num->(term)list->term) (f:num)
                        (fargs:(term)list) \/
                        (Fn:num->(term)list->term) (f:num)
                        (fargs:(term)list) <<
                        (gi:term) \/
                        (gi:term) =
                        (Fn:num->(term)list->term) (f:num)
                        (fargs:(term)list) [29]
                proof
                  let gi be term;
                  assume (MEM:term->(term)list->bool) (gi:term)
                         (gargs:(term)list) [30];
                  (FVT:term->num->bool) (gi:term) = {} [31]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [FVT_FUN_EMPTY]),22,21,20,30;
                  (termsize:term->num) (gi:term) +
                  (termsize:term->num)
                  ((Fn:num->(term)list->term) (f:num)
                  (fargs:(term)list)) <
                  (termsize:term->num)
                  ((Fn:num->(term)list->term) (f:num)
                  (fargs:(term)list)) +
                  (termsize:term->num)
                  ((Fn:num->(term)list->term) (g:num)
                  (gargs:(term)list)) /\
                  (FVT:term->num->bool) (gi:term) = {} /\
                  (FVT:term->num->bool)
                  ((Fn:num->(term)list->term) (f:num)
                  (fargs:(term)list)) =
                  {} [32] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [LT_ADD_LCANCEL;
  LT_ADD_RCANCEL;
  DESCENDANT_SMALLER;
  ARITH_RULE (parse_term "a + b < b + c <=> a < c");
  LT_ADD2]),22,21,20,30,31;
                  ?(m:num).
                      (termsize:term->num) (gi:term) +
                      (termsize:term->num)
                      ((Fn:num->(term)list->term) (f:num)
                      (fargs:(term)list)) =
                      (m:num) /\
                      (m:num) <
                      (termsize:term->num)
                      ((Fn:num->(term)list->term) (f:num)
                      (fargs:(term)list)) +
                      (termsize:term->num)
                      ((Fn:num->(term)list->term) (g:num)
                      (gargs:(term)list)) /\
                      (FVT:term->num->bool) (gi:term) = {} /\
                      (FVT:term->num->bool)
                      ((Fn:num->(term)list->term) (f:num)
                      (fargs:(term)list)) =
                      {} [33]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM1]),22,21,20,30,32;
                  ?(m:num).
                      (m:num) <
                      (termsize:term->num)
                      ((Fn:num->(term)list->term) (f:num)
                      (fargs:(term)list)) +
                      (termsize:term->num)
                      ((Fn:num->(term)list->term) (g:num)
                      (gargs:(term)list)) /\
                      (termsize:term->num) (gi:term) +
                      (termsize:term->num)
                      ((Fn:num->(term)list->term) (f:num)
                      (fargs:(term)list)) =
                      (m:num) /\
                      (FVT:term->num->bool) (gi:term) = {} /\
                      (FVT:term->num->bool)
                      ((Fn:num->(term)list->term) (f:num)
                      (fargs:(term)list)) =
                      {} [34]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "a /\\ b /\\ c /\\ d <=> b /\\ a /\\ c /\\ d")]),22,21,20,30,33;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),22,21,20,30,34;
                !(fi:term) (gi:term).
                    (MEM:term->(term)list->bool) (gi:term)
                    (gargs:(term)list)
                    ==> (MEM:term->(term)list->bool) (fi:term)
                        (fargs:(term)list)
                    ==> (fi:term) << (gi:term) \/
                        (gi:term) << (fi:term) \/
                        (fi:term) = (gi:term) [35]
                proof
                  let fi gi be term;
                  assume (MEM:term->(term)list->bool) (gi:term)
                         (gargs:(term)list) [36];
                  assume (MEM:term->(term)list->bool) (fi:term)
                         (fargs:(term)list) [37];
                  (FVT:term->num->bool) (fi:term) = {} /\
                  (FVT:term->num->bool) (gi:term) = {} [38]
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [FVT_FUN_EMPTY]),22,21,20,37,36;
                  (termsize:term->num) (fi:term) +
                  (termsize:term->num) (gi:term) <
                  (termsize:term->num)
                  ((Fn:num->(term)list->term) (f:num)
                  (fargs:(term)list)) +
                  (termsize:term->num)
                  ((Fn:num->(term)list->term) (g:num)
                  (gargs:(term)list)) /\
                  (FVT:term->num->bool) (fi:term) = {} /\
                  (FVT:term->num->bool) (gi:term) = {} [39] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [LT_ADD_LCANCEL;
  LT_ADD_RCANCEL;
  DESCENDANT_SMALLER;
  ARITH_RULE (parse_term "a + b < b + c <=> a < c");
  LT_ADD2]),22,21,20,37,36,38;
                  ?(m:num).
                      (termsize:term->num) (fi:term) +
                      (termsize:term->num) (gi:term) =
                      (m:num) /\
                      (m:num) <
                      (termsize:term->num)
                      ((Fn:num->(term)list->term) (f:num)
                      (fargs:(term)list)) +
                      (termsize:term->num)
                      ((Fn:num->(term)list->term) (g:num)
                      (gargs:(term)list)) /\
                      (FVT:term->num->bool) (fi:term) = {} /\
                      (FVT:term->num->bool) (gi:term) = {} [40]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [UNWIND_THM1]),22,21,20,37,36,39;
                  ?(m:num).
                      (m:num) <
                      (termsize:term->num)
                      ((Fn:num->(term)list->term) (f:num)
                      (fargs:(term)list)) +
                      (termsize:term->num)
                      ((Fn:num->(term)list->term) (g:num)
                      (gargs:(term)list)) /\
                      (termsize:term->num) (fi:term) +
                      (termsize:term->num) (gi:term) =
                      (m:num) /\
                      (FVT:term->num->bool) (fi:term) = {} /\
                      (FVT:term->num->bool) (gi:term) = {} [41]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "a /\\ b /\\ c /\\ d <=> b /\\ a /\\ c /\\ d")]),22,21,20,37,36,40;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_ASSUM MATCH_MP_TAC),22,21,20,37,36,41;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""] 3 (REPEAT STRIP_TAC),22,21,20,23,29,35;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [RIGHT_IMP_FORALL_THM; IMP_IMP])),18,17,16,19;
            (!(fi:term).
                 (MEM:term->(term)list->bool) (fi:term)
                 (fargs:(term)list)
                 ==> (fi:term) <<
                     (Fn:num->(term)list->term) (g:num)
                     (gargs:(term)list) \/
                     (Fn:num->(term)list->term) (g:num)
                     (gargs:(term)list) <<
                     (fi:term) \/
                     (fi:term) =
                     (Fn:num->(term)list->term) (g:num)
                     (gargs:(term)list)) /\
            (!(gi:term).
                 (MEM:term->(term)list->bool) (gi:term)
                 (gargs:(term)list)
                 ==> (gi:term) <<
                     (Fn:num->(term)list->term) (f:num)
                     (fargs:(term)list) \/
                     (Fn:num->(term)list->term) (f:num)
                     (fargs:(term)list) <<
                     (gi:term) \/
                     (gi:term) =
                     (Fn:num->(term)list->term) (f:num)
                     (fargs:(term)list)) /\
            (!(fi:term) (gi:term).
                 (MEM:term->(term)list->bool) (fi:term)
                 (fargs:(term)list) /\
                 (MEM:term->(term)list->bool) (gi:term)
                 (gargs:(term)list)
                 ==> (fi:term) << (gi:term) \/
                     (gi:term) << (fi:term) \/
                     (fi:term) = (gi:term)) [42] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_THEN (parse_term "termsize (Fn f fargs) + termsize (Fn g gargs) = n")
  ((o) SUBST_ALL_TAC SYM)),4,14,13,12,15;
            (!(fi:term) (gi:term).
                 (MEM:term->(term)list->bool) (fi:term)
                 (fargs:(term)list) /\
                 (MEM:term->(term)list->bool) (gi:term)
                 (gargs:(term)list)
                 ==> (fi:term) << (gi:term) \/
                     (gi:term) << (fi:term) \/
                     (fi:term) = (gi:term))
            ==> (!(gi:term).
                     (MEM:term->(term)list->bool) (gi:term)
                     (gargs:(term)list)
                     ==> (gi:term) <<
                         (Fn:num->(term)list->term) (f:num)
                         (fargs:(term)list) \/
                         (Fn:num->(term)list->term) (f:num)
                         (fargs:(term)list) <<
                         (gi:term) \/
                         (gi:term) =
                         (Fn:num->(term)list->term) (f:num)
                         (fargs:(term)list))
            ==> (!(fi:term).
                     (MEM:term->(term)list->bool) (fi:term)
                     (fargs:(term)list)
                     ==> (fi:term) <<
                         (Fn:num->(term)list->term) (g:num)
                         (gargs:(term)list) \/
                         (Fn:num->(term)list->term) (g:num)
                         (gargs:(term)list) <<
                         (fi:term) \/
                         (fi:term) =
                         (Fn:num->(term)list->term) (g:num)
                         (gargs:(term)list))
            ==> (Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
                (Fn:num->(term)list->term) (g:num) (gargs:(term)list) \/
                (Fn:num->(term)list->term) (g:num) (gargs:(term)list) <<
                (Fn:num->(term)list->term) (f:num) (fargs:(term)list) \/
                (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
                (Fn:num->(term)list->term) (g:num) (gargs:(term)list) [43]
            proof
              assume !(fi:term) (gi:term).
                         (MEM:term->(term)list->bool) (fi:term)
                         (fargs:(term)list) /\
                         (MEM:term->(term)list->bool) (gi:term)
                         (gargs:(term)list)
                         ==> (fi:term) << (gi:term) \/
                             (gi:term) << (fi:term) \/
                             (fi:term) = (gi:term) [44];
              assume !(gi:term).
                         (MEM:term->(term)list->bool) (gi:term)
                         (gargs:(term)list)
                         ==> (gi:term) <<
                             (Fn:num->(term)list->term) (f:num)
                             (fargs:(term)list) \/
                             (Fn:num->(term)list->term) (f:num)
                             (fargs:(term)list) <<
                             (gi:term) \/
                             (gi:term) =
                             (Fn:num->(term)list->term) (f:num)
                             (fargs:(term)list) [45];
              assume !(fi:term).
                         (MEM:term->(term)list->bool) (fi:term)
                         (fargs:(term)list)
                         ==> (fi:term) <<
                             (Fn:num->(term)list->term) (g:num)
                             (gargs:(term)list) \/
                             (Fn:num->(term)list->term) (g:num)
                             (gargs:(term)list) <<
                             (fi:term) \/
                             (fi:term) =
                             (Fn:num->(term)list->term) (g:num)
                             (gargs:(term)list) [46];
              (?(a:term).
                   (MEM:term->(term)list->bool) (a:term)
                   (gargs:(term)list) /\
                   ((Fn:num->(term)list->term) (f:num)
                    (fargs:(term)list) <<
                    (a:term) \/
                    (Fn:num->(term)list->term) (f:num)
                    (fargs:(term)list) =
                    (a:term))) \/
              ~(?(a:term).
                    (MEM:term->(term)list->bool) (a:term)
                    (gargs:(term)list) /\
                    ((Fn:num->(term)list->term) (f:num)
                     (fargs:(term)list) <<
                     (a:term) \/
                     (Fn:num->(term)list->term) (f:num)
                     (fargs:(term)list) =
                     (a:term))) /\
              (!(a:term).
                   (MEM:term->(term)list->bool) (a:term)
                   (gargs:(term)list)
                   ==> (a:term) <<
                       (Fn:num->(term)list->term) (f:num)
                       (fargs:(term)list)) [47]
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,14,13,12,46,45,44;
              (?(a:term).
                   (MEM:term->(term)list->bool) (a:term)
                   (gargs:(term)list) /\
                   ((Fn:num->(term)list->term) (f:num)
                    (fargs:(term)list) <<
                    (a:term) \/
                    (Fn:num->(term)list->term) (f:num)
                    (fargs:(term)list) =
                    (a:term)))
              ==> ((?(gi:term).
                        (MEM:term->(term)list->bool) (gi:term)
                        (gargs:(term)list) /\
                        ((Fn:num->(term)list->term) (f:num)
                         (fargs:(term)list) <<
                         (gi:term) \/
                         (Fn:num->(term)list->term) (f:num)
                         (fargs:(term)list) =
                         (gi:term))) \/
                   (!(fi:term).
                        (MEM:term->(term)list->bool) (fi:term)
                        (fargs:(term)list)
                        ==> (fi:term) <<
                            (Fn:num->(term)list->term) (g:num)
                            (gargs:(term)list)) /\
                   (((f:num) < (g:num) \/
                     (f:num) = (g:num) /\
                     (LENGTH:(term)list->num) (fargs:(term)list) <
                     (LENGTH:(term)list->num) (gargs:(term)list)) \/
                    (f:num) = (g:num) /\
                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                    ((<<):term->term->bool)
                    (fargs:(term)list)
                    (gargs:(term)list))) \/
                  ((?(gi:term).
                        (MEM:term->(term)list->bool) (gi:term)
                        (fargs:(term)list) /\
                        ((Fn:num->(term)list->term) (g:num)
                         (gargs:(term)list) <<
                         (gi:term) \/
                         (Fn:num->(term)list->term) (g:num)
                         (gargs:(term)list) =
                         (gi:term))) \/
                   (!(fi:term).
                        (MEM:term->(term)list->bool) (fi:term)
                        (gargs:(term)list)
                        ==> (fi:term) <<
                            (Fn:num->(term)list->term) (f:num)
                            (fargs:(term)list)) /\
                   (((g:num) < (f:num) \/
                     (g:num) = (f:num) /\
                     (LENGTH:(term)list->num) (gargs:(term)list) <
                     (LENGTH:(term)list->num) (fargs:(term)list)) \/
                    (g:num) = (f:num) /\
                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                    ((<<):term->term->bool)
                    (gargs:(term)list)
                    (fargs:(term)list))) \/
                  (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
                  (Fn:num->(term)list->term) (g:num) (gargs:(term)list) [48]
              proof
                assume ?(a:term).
                           (MEM:term->(term)list->bool) (a:term)
                           (gargs:(term)list) /\
                           ((Fn:num->(term)list->term) (f:num)
                            (fargs:(term)list) <<
                            (a:term) \/
                            (Fn:num->(term)list->term) (f:num)
                            (fargs:(term)list) =
                            (a:term)) [49];
              qed
                by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,14,13,12,46,45,44,49;
              ~(?(a:term).
                    (MEM:term->(term)list->bool) (a:term)
                    (gargs:(term)list) /\
                    ((Fn:num->(term)list->term) (f:num)
                     (fargs:(term)list) <<
                     (a:term) \/
                     (Fn:num->(term)list->term) (f:num)
                     (fargs:(term)list) =
                     (a:term))) /\
              (!(a:term).
                   (MEM:term->(term)list->bool) (a:term)
                   (gargs:(term)list)
                   ==> (a:term) <<
                       (Fn:num->(term)list->term) (f:num)
                       (fargs:(term)list))
              ==> ((?(gi:term).
                        (MEM:term->(term)list->bool) (gi:term)
                        (gargs:(term)list) /\
                        ((Fn:num->(term)list->term) (f:num)
                         (fargs:(term)list) <<
                         (gi:term) \/
                         (Fn:num->(term)list->term) (f:num)
                         (fargs:(term)list) =
                         (gi:term))) \/
                   (!(fi:term).
                        (MEM:term->(term)list->bool) (fi:term)
                        (fargs:(term)list)
                        ==> (fi:term) <<
                            (Fn:num->(term)list->term) (g:num)
                            (gargs:(term)list)) /\
                   (((f:num) < (g:num) \/
                     (f:num) = (g:num) /\
                     (LENGTH:(term)list->num) (fargs:(term)list) <
                     (LENGTH:(term)list->num) (gargs:(term)list)) \/
                    (f:num) = (g:num) /\
                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                    ((<<):term->term->bool)
                    (fargs:(term)list)
                    (gargs:(term)list))) \/
                  ((?(gi:term).
                        (MEM:term->(term)list->bool) (gi:term)
                        (fargs:(term)list) /\
                        ((Fn:num->(term)list->term) (g:num)
                         (gargs:(term)list) <<
                         (gi:term) \/
                         (Fn:num->(term)list->term) (g:num)
                         (gargs:(term)list) =
                         (gi:term))) \/
                   (!(fi:term).
                        (MEM:term->(term)list->bool) (fi:term)
                        (gargs:(term)list)
                        ==> (fi:term) <<
                            (Fn:num->(term)list->term) (f:num)
                            (fargs:(term)list)) /\
                   (((g:num) < (f:num) \/
                     (g:num) = (f:num) /\
                     (LENGTH:(term)list->num) (gargs:(term)list) <
                     (LENGTH:(term)list->num) (fargs:(term)list)) \/
                    (g:num) = (f:num) /\
                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                    ((<<):term->term->bool)
                    (gargs:(term)list)
                    (fargs:(term)list))) \/
                  (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
                  (Fn:num->(term)list->term) (g:num) (gargs:(term)list) [50]
              proof
                assume ~(?(a:term).
                             (MEM:term->(term)list->bool) (a:term)
                             (gargs:(term)list) /\
                             ((Fn:num->(term)list->term) (f:num)
                              (fargs:(term)list) <<
                              (a:term) \/
                              (Fn:num->(term)list->term) (f:num)
                              (fargs:(term)list) =
                              (a:term))) /\
                       (!(a:term).
                            (MEM:term->(term)list->bool) (a:term)
                            (gargs:(term)list)
                            ==> (a:term) <<
                                (Fn:num->(term)list->term) (f:num)
                                (fargs:(term)list)) [51];
                (?(a:term).
                     (MEM:term->(term)list->bool) (a:term)
                     (fargs:(term)list) /\
                     ((Fn:num->(term)list->term) (g:num)
                      (gargs:(term)list) <<
                      (a:term) \/
                      (Fn:num->(term)list->term) (g:num)
                      (gargs:(term)list) =
                      (a:term))) \/
                ~(?(a:term).
                      (MEM:term->(term)list->bool) (a:term)
                      (fargs:(term)list) /\
                      ((Fn:num->(term)list->term) (g:num)
                       (gargs:(term)list) <<
                       (a:term) \/
                       (Fn:num->(term)list->term) (g:num)
                       (gargs:(term)list) =
                       (a:term))) /\
                (!(a:term).
                     (MEM:term->(term)list->bool) (a:term)
                     (fargs:(term)list)
                     ==> (a:term) <<
                         (Fn:num->(term)list->term) (g:num)
                         (gargs:(term)list)) [52]
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),4,14,13,12,46,45,44,51;
                (?(a:term).
                     (MEM:term->(term)list->bool) (a:term)
                     (fargs:(term)list) /\
                     ((Fn:num->(term)list->term) (g:num)
                      (gargs:(term)list) <<
                      (a:term) \/
                      (Fn:num->(term)list->term) (g:num)
                      (gargs:(term)list) =
                      (a:term)))
                ==> ((?(gi:term).
                          (MEM:term->(term)list->bool) (gi:term)
                          (gargs:(term)list) /\
                          ((Fn:num->(term)list->term) (f:num)
                           (fargs:(term)list) <<
                           (gi:term) \/
                           (Fn:num->(term)list->term) (f:num)
                           (fargs:(term)list) =
                           (gi:term))) \/
                     (!(fi:term).
                          (MEM:term->(term)list->bool) (fi:term)
                          (fargs:(term)list)
                          ==> (fi:term) <<
                              (Fn:num->(term)list->term) (g:num)
                              (gargs:(term)list)) /\
                     (((f:num) < (g:num) \/
                       (f:num) = (g:num) /\
                       (LENGTH:(term)list->num) (fargs:(term)list) <
                       (LENGTH:(term)list->num) (gargs:(term)list)) \/
                      (f:num) = (g:num) /\
                      (LEX:(term->term->bool)->(term)list->(term)list->bool)
                      ((<<):term->term->bool)
                      (fargs:(term)list)
                      (gargs:(term)list))) \/
                    ((?(gi:term).
                          (MEM:term->(term)list->bool) (gi:term)
                          (fargs:(term)list) /\
                          ((Fn:num->(term)list->term) (g:num)
                           (gargs:(term)list) <<
                           (gi:term) \/
                           (Fn:num->(term)list->term) (g:num)
                           (gargs:(term)list) =
                           (gi:term))) \/
                     (!(fi:term).
                          (MEM:term->(term)list->bool) (fi:term)
                          (gargs:(term)list)
                          ==> (fi:term) <<
                              (Fn:num->(term)list->term) (f:num)
                              (fargs:(term)list)) /\
                     (((g:num) < (f:num) \/
                       (g:num) = (f:num) /\
                       (LENGTH:(term)list->num) (gargs:(term)list) <
                       (LENGTH:(term)list->num) (fargs:(term)list)) \/
                      (g:num) = (f:num) /\
                      (LEX:(term->term->bool)->(term)list->(term)list->bool)
                      ((<<):term->term->bool)
                      (gargs:(term)list)
                      (fargs:(term)list))) \/
                    (Fn:num->(term)list->term) (f:num)
                    (fargs:(term)list) =
                    (Fn:num->(term)list->term) (g:num)
                    (gargs:(term)list) [53]
                proof
                  assume ?(a:term).
                             (MEM:term->(term)list->bool) (a:term)
                             (fargs:(term)list) /\
                             ((Fn:num->(term)list->term) (g:num)
                              (gargs:(term)list) <<
                              (a:term) \/
                              (Fn:num->(term)list->term) (g:num)
                              (gargs:(term)list) =
                              (a:term)) [54];
                qed
                  by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC []),4,14,13,12,46,45,44,51,54;
                ~(?(a:term).
                      (MEM:term->(term)list->bool) (a:term)
                      (fargs:(term)list) /\
                      ((Fn:num->(term)list->term) (g:num)
                       (gargs:(term)list) <<
                       (a:term) \/
                       (Fn:num->(term)list->term) (g:num)
                       (gargs:(term)list) =
                       (a:term))) /\
                (!(a:term).
                     (MEM:term->(term)list->bool) (a:term)
                     (fargs:(term)list)
                     ==> (a:term) <<
                         (Fn:num->(term)list->term) (g:num)
                         (gargs:(term)list))
                ==> ((?(gi:term).
                          (MEM:term->(term)list->bool) (gi:term)
                          (gargs:(term)list) /\
                          ((Fn:num->(term)list->term) (f:num)
                           (fargs:(term)list) <<
                           (gi:term) \/
                           (Fn:num->(term)list->term) (f:num)
                           (fargs:(term)list) =
                           (gi:term))) \/
                     (!(fi:term).
                          (MEM:term->(term)list->bool) (fi:term)
                          (fargs:(term)list)
                          ==> (fi:term) <<
                              (Fn:num->(term)list->term) (g:num)
                              (gargs:(term)list)) /\
                     (((f:num) < (g:num) \/
                       (f:num) = (g:num) /\
                       (LENGTH:(term)list->num) (fargs:(term)list) <
                       (LENGTH:(term)list->num) (gargs:(term)list)) \/
                      (f:num) = (g:num) /\
                      (LEX:(term->term->bool)->(term)list->(term)list->bool)
                      ((<<):term->term->bool)
                      (fargs:(term)list)
                      (gargs:(term)list))) \/
                    ((?(gi:term).
                          (MEM:term->(term)list->bool) (gi:term)
                          (fargs:(term)list) /\
                          ((Fn:num->(term)list->term) (g:num)
                           (gargs:(term)list) <<
                           (gi:term) \/
                           (Fn:num->(term)list->term) (g:num)
                           (gargs:(term)list) =
                           (gi:term))) \/
                     (!(fi:term).
                          (MEM:term->(term)list->bool) (fi:term)
                          (gargs:(term)list)
                          ==> (fi:term) <<
                              (Fn:num->(term)list->term) (f:num)
                              (fargs:(term)list)) /\
                     (((g:num) < (f:num) \/
                       (g:num) = (f:num) /\
                       (LENGTH:(term)list->num) (gargs:(term)list) <
                       (LENGTH:(term)list->num) (fargs:(term)list)) \/
                      (g:num) = (f:num) /\
                      (LEX:(term->term->bool)->(term)list->(term)list->bool)
                      ((<<):term->term->bool)
                      (gargs:(term)list)
                      (fargs:(term)list))) \/
                    (Fn:num->(term)list->term) (f:num)
                    (fargs:(term)list) =
                    (Fn:num->(term)list->term) (g:num)
                    (gargs:(term)list) [55]
                proof
                  assume ~(?(a:term).
                               (MEM:term->(term)list->bool) (a:term)
                               (fargs:(term)list) /\
                               ((Fn:num->(term)list->term) (g:num)
                                (gargs:(term)list) <<
                                (a:term) \/
                                (Fn:num->(term)list->term) (g:num)
                                (gargs:(term)list) =
                                (a:term))) /\
                         (!(a:term).
                              (MEM:term->(term)list->bool) (a:term)
                              (fargs:(term)list)
                              ==> (a:term) <<
                                  (Fn:num->(term)list->term) (g:num)
                                  (gargs:(term)list)) [56];
                  (f:num) < (g:num)
                  ==> (((f:num) < (g:num) \/
                        (f:num) = (g:num) /\
                        (LENGTH:(term)list->num) (fargs:(term)list) <
                        (LENGTH:(term)list->num) (gargs:(term)list)) \/
                       (f:num) = (g:num) /\
                       (LEX:(term->term->bool)->(term)list->(term)list->bool)
                       ((<<):term->term->bool)
                       (fargs:(term)list)
                       (gargs:(term)list)) \/
                      (((g:num) < (f:num) \/
                        (g:num) = (f:num) /\
                        (LENGTH:(term)list->num) (gargs:(term)list) <
                        (LENGTH:(term)list->num) (fargs:(term)list)) \/
                       (g:num) = (f:num) /\
                       (LEX:(term->term->bool)->(term)list->(term)list->bool)
                       ((<<):term->term->bool)
                       (gargs:(term)list)
                       (fargs:(term)list)) \/
                      (f:num) = (g:num) /\
                      (fargs:(term)list) = (gargs:(term)list) [57]
                  proof
                    assume (f:num) < (g:num) [58];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LT_REFL]),4,14,13,12,46,45,44,51,56,58;
                  (g:num) < (f:num)
                  ==> (((f:num) < (g:num) \/
                        (f:num) = (g:num) /\
                        (LENGTH:(term)list->num) (fargs:(term)list) <
                        (LENGTH:(term)list->num) (gargs:(term)list)) \/
                       (f:num) = (g:num) /\
                       (LEX:(term->term->bool)->(term)list->(term)list->bool)
                       ((<<):term->term->bool)
                       (fargs:(term)list)
                       (gargs:(term)list)) \/
                      (((g:num) < (f:num) \/
                        (g:num) = (f:num) /\
                        (LENGTH:(term)list->num) (gargs:(term)list) <
                        (LENGTH:(term)list->num) (fargs:(term)list)) \/
                       (g:num) = (f:num) /\
                       (LEX:(term->term->bool)->(term)list->(term)list->bool)
                       ((<<):term->term->bool)
                       (gargs:(term)list)
                       (fargs:(term)list)) \/
                      (f:num) = (g:num) /\
                      (fargs:(term)list) = (gargs:(term)list) [59]
                  proof
                    assume (g:num) < (f:num) [60];
                  qed
                    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LT_REFL]),4,14,13,12,46,45,44,51,56,60;
                  (f:num) = (g:num)
                  ==> (((f:num) < (g:num) \/
                        (f:num) = (g:num) /\
                        (LENGTH:(term)list->num) (fargs:(term)list) <
                        (LENGTH:(term)list->num) (gargs:(term)list)) \/
                       (f:num) = (g:num) /\
                       (LEX:(term->term->bool)->(term)list->(term)list->bool)
                       ((<<):term->term->bool)
                       (fargs:(term)list)
                       (gargs:(term)list)) \/
                      (((g:num) < (f:num) \/
                        (g:num) = (f:num) /\
                        (LENGTH:(term)list->num) (gargs:(term)list) <
                        (LENGTH:(term)list->num) (fargs:(term)list)) \/
                       (g:num) = (f:num) /\
                       (LEX:(term->term->bool)->(term)list->(term)list->bool)
                       ((<<):term->term->bool)
                       (gargs:(term)list)
                       (fargs:(term)list)) \/
                      (f:num) = (g:num) /\
                      (fargs:(term)list) = (gargs:(term)list) [61]
                  proof
                    assume (f:num) = (g:num) [62];
                    (LENGTH:(term)list->num) (fargs:(term)list) <
                    (LENGTH:(term)list->num) (gargs:(term)list)
                    ==> ((LENGTH:(term)list->num) (fargs:(term)list) <
                         (LENGTH:(term)list->num) (gargs:(term)list) \/
                         (LEX:(term->term->bool)->(term)list->(term)list->bool)
                         ((<<):term->term->bool)
                         (fargs:(term)list)
                         (gargs:(term)list)) \/
                        ((LENGTH:(term)list->num) (gargs:(term)list) <
                         (LENGTH:(term)list->num) (fargs:(term)list) \/
                         (LEX:(term->term->bool)->(term)list->(term)list->bool)
                         ((<<):term->term->bool)
                         (gargs:(term)list)
                         (fargs:(term)list)) \/
                        (fargs:(term)list) = (gargs:(term)list) [63]
                    proof
                      assume (LENGTH:(term)list->num) (fargs:(term)list) <
                             (LENGTH:(term)list->num) (gargs:(term)list) [64];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LT_REFL]),4,14,13,12,46,45,44,51,56,62,64;
                    (LENGTH:(term)list->num) (gargs:(term)list) <
                    (LENGTH:(term)list->num) (fargs:(term)list)
                    ==> ((LENGTH:(term)list->num) (fargs:(term)list) <
                         (LENGTH:(term)list->num) (gargs:(term)list) \/
                         (LEX:(term->term->bool)->(term)list->(term)list->bool)
                         ((<<):term->term->bool)
                         (fargs:(term)list)
                         (gargs:(term)list)) \/
                        ((LENGTH:(term)list->num) (gargs:(term)list) <
                         (LENGTH:(term)list->num) (fargs:(term)list) \/
                         (LEX:(term->term->bool)->(term)list->(term)list->bool)
                         ((<<):term->term->bool)
                         (gargs:(term)list)
                         (fargs:(term)list)) \/
                        (fargs:(term)list) = (gargs:(term)list) [65]
                    proof
                      assume (LENGTH:(term)list->num)
                             (gargs:(term)list) <
                             (LENGTH:(term)list->num)
                             (fargs:(term)list) [66];
                    qed
                      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [LT_REFL]),4,14,13,12,46,45,44,51,56,62,66;
                    (LENGTH:(term)list->num) (fargs:(term)list) =
                    (LENGTH:(term)list->num) (gargs:(term)list)
                    ==> ((LENGTH:(term)list->num) (fargs:(term)list) <
                         (LENGTH:(term)list->num) (gargs:(term)list) \/
                         (LEX:(term->term->bool)->(term)list->(term)list->bool)
                         ((<<):term->term->bool)
                         (fargs:(term)list)
                         (gargs:(term)list)) \/
                        ((LENGTH:(term)list->num) (gargs:(term)list) <
                         (LENGTH:(term)list->num) (fargs:(term)list) \/
                         (LEX:(term->term->bool)->(term)list->(term)list->bool)
                         ((<<):term->term->bool)
                         (gargs:(term)list)
                         (fargs:(term)list)) \/
                        (fargs:(term)list) = (gargs:(term)list) [67]
                    proof
                      assume (LENGTH:(term)list->num)
                             (fargs:(term)list) =
                             (LENGTH:(term)list->num)
                             (gargs:(term)list) [68];
                      (LENGTH:(term)list->num) (fargs:(term)list) =
                      (LENGTH:(term)list->num) (gargs:(term)list) /\
                      (!(fi:term) (gi:term).
                           (MEM:term->(term)list->bool) (fi:term)
                           (fargs:(term)list) /\
                           (MEM:term->(term)list->bool) (gi:term)
                           (gargs:(term)list)
                           ==> (fi:term) << (gi:term) \/
                               (gi:term) << (fi:term) \/
                               (fi:term) = (gi:term)) [69]
                        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_SIMP_TAC []),4,14,13,12,46,45,44,51,56,62,68;
                      (LEX:(term->term->bool)->(term)list->(term)list->bool)
                      ((<<):term->term->bool)
                      (fargs:(term)list)
                      (gargs:(term)list) \/
                      (LEX:(term->term->bool)->(term)list->(term)list->bool)
                      ((<<):term->term->bool)
                      (gargs:(term)list)
                      (fargs:(term)list) \/
                      (fargs:(term)list) = (gargs:(term)list) [70]
                        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC LEX_TOTAL),4,14,13,12,46,45,44,51,56,62,68,69;
                    qed
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_REFL]),4,14,13,12,46,45,44,51,56,62,68,70;
                    ((LENGTH:(term)list->num) (fargs:(term)list) <
                     (LENGTH:(term)list->num) (gargs:(term)list) \/
                     (LEX:(term->term->bool)->(term)list->(term)list->bool)
                     ((<<):term->term->bool)
                     (fargs:(term)list)
                     (gargs:(term)list)) \/
                    ((LENGTH:(term)list->num) (gargs:(term)list) <
                     (LENGTH:(term)list->num) (fargs:(term)list) \/
                     (LEX:(term->term->bool)->(term)list->(term)list->bool)
                     ((<<):term->term->bool)
                     (gargs:(term)list)
                     (fargs:(term)list)) \/
                    (fargs:(term)list) = (gargs:(term)list) [71]
                      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
  (SPECL
     [parse_term "LENGTH(fargs:term list)";
     parse_term "LENGTH(gargs:term list)"] LT_CASES)),4,14,13,12,46,45,44,51,56,62,63,65,67;
                  qed
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [LT_REFL]),4,14,13,12,46,45,44,51,56,62,71;
                  (((f:num) < (g:num) \/
                    (f:num) = (g:num) /\
                    (LENGTH:(term)list->num) (fargs:(term)list) <
                    (LENGTH:(term)list->num) (gargs:(term)list)) \/
                   (f:num) = (g:num) /\
                   (LEX:(term->term->bool)->(term)list->(term)list->bool)
                   ((<<):term->term->bool)
                   (fargs:(term)list)
                   (gargs:(term)list)) \/
                  (((g:num) < (f:num) \/
                    (g:num) = (f:num) /\
                    (LENGTH:(term)list->num) (gargs:(term)list) <
                    (LENGTH:(term)list->num) (fargs:(term)list)) \/
                   (g:num) = (f:num) /\
                   (LEX:(term->term->bool)->(term)list->(term)list->bool)
                   ((<<):term->term->bool)
                   (gargs:(term)list)
                   (fargs:(term)list)) \/
                  (f:num) = (g:num) /\
                  (fargs:(term)list) = (gargs:(term)list) [72]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 3 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
  (SPECL [parse_term "f:num"; parse_term "g:num"] LT_CASES)),4,14,13,12,46,45,44,51,56,57,59,61;
                  ((?(gi:term).
                        (MEM:term->(term)list->bool) (gi:term)
                        (gargs:(term)list) /\
                        ((Fn:num->(term)list->term) (f:num)
                         (fargs:(term)list) <<
                         (gi:term) \/
                         (Fn:num->(term)list->term) (f:num)
                         (fargs:(term)list) =
                         (gi:term))) \/
                   (!(fi:term).
                        (MEM:term->(term)list->bool) (fi:term)
                        (fargs:(term)list)
                        ==> (fi:term) <<
                            (Fn:num->(term)list->term) (g:num)
                            (gargs:(term)list)) /\
                   (((f:num) < (g:num) \/
                     (f:num) = (g:num) /\
                     (LENGTH:(term)list->num) (fargs:(term)list) <
                     (LENGTH:(term)list->num) (gargs:(term)list)) \/
                    (f:num) = (g:num) /\
                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                    ((<<):term->term->bool)
                    (fargs:(term)list)
                    (gargs:(term)list))) \/
                  ((?(gi:term).
                        (MEM:term->(term)list->bool) (gi:term)
                        (fargs:(term)list) /\
                        ((Fn:num->(term)list->term) (g:num)
                         (gargs:(term)list) <<
                         (gi:term) \/
                         (Fn:num->(term)list->term) (g:num)
                         (gargs:(term)list) =
                         (gi:term))) \/
                   (!(fi:term).
                        (MEM:term->(term)list->bool) (fi:term)
                        (gargs:(term)list)
                        ==> (fi:term) <<
                            (Fn:num->(term)list->term) (f:num)
                            (fargs:(term)list)) /\
                   (((g:num) < (f:num) \/
                     (g:num) = (f:num) /\
                     (LENGTH:(term)list->num) (gargs:(term)list) <
                     (LENGTH:(term)list->num) (fargs:(term)list)) \/
                    (g:num) = (f:num) /\
                    (LEX:(term->term->bool)->(term)list->(term)list->bool)
                    ((<<):term->term->bool)
                    (gargs:(term)list)
                    (fargs:(term)list))) \/
                  (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
                  (Fn:num->(term)list->term) (g:num) (gargs:(term)list) [73]
                    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [term_INJ]),4,14,13,12,46,45,44,51,56,72;
                qed
                  by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,14,13,12,46,45,44,51,56,73;
                ((?(gi:term).
                      (MEM:term->(term)list->bool) (gi:term)
                      (gargs:(term)list) /\
                      ((Fn:num->(term)list->term) (f:num)
                       (fargs:(term)list) <<
                       (gi:term) \/
                       (Fn:num->(term)list->term) (f:num)
                       (fargs:(term)list) =
                       (gi:term))) \/
                 (!(fi:term).
                      (MEM:term->(term)list->bool) (fi:term)
                      (fargs:(term)list)
                      ==> (fi:term) <<
                          (Fn:num->(term)list->term) (g:num)
                          (gargs:(term)list)) /\
                 (((f:num) < (g:num) \/
                   (f:num) = (g:num) /\
                   (LENGTH:(term)list->num) (fargs:(term)list) <
                   (LENGTH:(term)list->num) (gargs:(term)list)) \/
                  (f:num) = (g:num) /\
                  (LEX:(term->term->bool)->(term)list->(term)list->bool)
                  ((<<):term->term->bool)
                  (fargs:(term)list)
                  (gargs:(term)list))) \/
                ((?(gi:term).
                      (MEM:term->(term)list->bool) (gi:term)
                      (fargs:(term)list) /\
                      ((Fn:num->(term)list->term) (g:num)
                       (gargs:(term)list) <<
                       (gi:term) \/
                       (Fn:num->(term)list->term) (g:num)
                       (gargs:(term)list) =
                       (gi:term))) \/
                 (!(fi:term).
                      (MEM:term->(term)list->bool) (fi:term)
                      (gargs:(term)list)
                      ==> (fi:term) <<
                          (Fn:num->(term)list->term) (f:num)
                          (fargs:(term)list)) /\
                 (((g:num) < (f:num) \/
                   (g:num) = (f:num) /\
                   (LENGTH:(term)list->num) (gargs:(term)list) <
                   (LENGTH:(term)list->num) (fargs:(term)list)) \/
                  (g:num) = (f:num) /\
                  (LEX:(term->term->bool)->(term)list->(term)list->bool)
                  ((<<):term->term->bool)
                  (gargs:(term)list)
                  (fargs:(term)list))) \/
                (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
                (Fn:num->(term)list->term) (g:num) (gargs:(term)list) [74] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 3 (SUBGOAL_THEN
  (parse_term
     "(?a. MEM a fargs /\\ (Fn g gargs << a \\/ (Fn g gargs = a))) \\/\n    ~(?a. MEM a fargs /\\ (Fn g gargs << a \\/ (Fn g gargs = a))) /\\\n    (!a. MEM a fargs ==> a << Fn g gargs)")
  DISJ_CASES_TAC),4,14,13,12,46,45,44,51,52,53,55;
              qed
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,14,13,12,46,45,44,51,74;
              ((?(gi:term).
                    (MEM:term->(term)list->bool) (gi:term)
                    (gargs:(term)list) /\
                    ((Fn:num->(term)list->term) (f:num)
                     (fargs:(term)list) <<
                     (gi:term) \/
                     (Fn:num->(term)list->term) (f:num)
                     (fargs:(term)list) =
                     (gi:term))) \/
               (!(fi:term).
                    (MEM:term->(term)list->bool) (fi:term)
                    (fargs:(term)list)
                    ==> (fi:term) <<
                        (Fn:num->(term)list->term) (g:num)
                        (gargs:(term)list)) /\
               (((f:num) < (g:num) \/
                 (f:num) = (g:num) /\
                 (LENGTH:(term)list->num) (fargs:(term)list) <
                 (LENGTH:(term)list->num) (gargs:(term)list)) \/
                (f:num) = (g:num) /\
                (LEX:(term->term->bool)->(term)list->(term)list->bool)
                ((<<):term->term->bool)
                (fargs:(term)list)
                (gargs:(term)list))) \/
              ((?(gi:term).
                    (MEM:term->(term)list->bool) (gi:term)
                    (fargs:(term)list) /\
                    ((Fn:num->(term)list->term) (g:num)
                     (gargs:(term)list) <<
                     (gi:term) \/
                     (Fn:num->(term)list->term) (g:num)
                     (gargs:(term)list) =
                     (gi:term))) \/
               (!(fi:term).
                    (MEM:term->(term)list->bool) (fi:term)
                    (gargs:(term)list)
                    ==> (fi:term) <<
                        (Fn:num->(term)list->term) (f:num)
                        (fargs:(term)list)) /\
               (((g:num) < (f:num) \/
                 (g:num) = (f:num) /\
                 (LENGTH:(term)list->num) (gargs:(term)list) <
                 (LENGTH:(term)list->num) (fargs:(term)list)) \/
                (g:num) = (f:num) /\
                (LEX:(term->term->bool)->(term)list->(term)list->bool)
                ((<<):term->term->bool)
                (gargs:(term)list)
                (fargs:(term)list))) \/
              (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
              (Fn:num->(term)list->term) (g:num) (gargs:(term)list) [75] by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 3 (SUBGOAL_THEN
  (parse_term
     "(?a. MEM a gargs /\\ (Fn f fargs << a \\/ (Fn f fargs = a))) \\/\n    ~(?a. MEM a gargs /\\ (Fn f fargs << a \\/ (Fn f fargs = a))) /\\\n    (!a. MEM a gargs ==> a << Fn f fargs)")
  DISJ_CASES_TAC),4,14,13,12,46,45,44,47,48,50;
              (Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
              (Fn:num->(term)list->term) (g:num) (gargs:(term)list) \/
              (Fn:num->(term)list->term) (g:num) (gargs:(term)list) <<
              (Fn:num->(term)list->term) (f:num) (fargs:(term)list) \/
              (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
              (Fn:num->(term)list->term) (g:num) (gargs:(term)list) [76]
                by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [LPO_CASES]),4,14,13,12,46,45,44,75;
            qed
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (ALL_TAC),4,14,13,12,46,45,44,76;
          qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(!fi. MEM fi fargs\n          ==> fi << Fn g gargs \\/ Fn g gargs << fi \\/ (fi = Fn g gargs)) /\\\n    (!gi. MEM gi gargs\n          ==> gi << Fn f fargs \\/ Fn f fargs << gi \\/ (gi = Fn f fargs)) /\\\n    (!fi gi. MEM fi fargs /\\ MEM gi gargs\n          ==> fi << gi \\/ gi << fi \\/ (fi = gi))")
  STRIP_ASSUME_TAC),4,14,13,12,42,43;
          (termsize:term->num)
          ((Fn:num->(term)list->term) (f:num) (fargs:(term)list)) +
          (termsize:term->num)
          ((Fn:num->(term)list->term) (g:num) (gargs:(term)list)) =
          (n:num) /\
          (FVT:term->num->bool)
          ((Fn:num->(term)list->term) (f:num) (fargs:(term)list)) =
          {} /\
          (FVT:term->num->bool)
          ((Fn:num->(term)list->term) (g:num) (gargs:(term)list)) =
          {}
          ==> (Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
              (Fn:num->(term)list->term) (g:num) (gargs:(term)list) \/
              (Fn:num->(term)list->term) (g:num) (gargs:(term)list) <<
              (Fn:num->(term)list->term) (f:num) (fargs:(term)list) \/
              (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
              (Fn:num->(term)list->term) (g:num) (gargs:(term)list) [77]
            by MIZ3_HOL_BRANCHES [""] 1 (STRIP_TAC),4,11;
        qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (K ALL_TAC)),4,77;
        !(s:num) (l:(term)list).
            (ALL:(term->bool)->(term)list->bool)
            (\(t:term).
                 (termsize:term->num)
                 ((Fn:num->(term)list->term) (f:num)
                 (fargs:(term)list)) +
                 (termsize:term->num) (t:term) =
                 (n:num) /\
                 (FVT:term->num->bool)
                 ((Fn:num->(term)list->term) (f:num)
                 (fargs:(term)list)) =
                 {} /\
                 (FVT:term->num->bool) (t:term) = {}
                 ==> (Fn:num->(term)list->term) (f:num)
                     (fargs:(term)list) <<
                     (t:term) \/
                     (t:term) <<
                     (Fn:num->(term)list->term) (f:num)
                     (fargs:(term)list) \/
                     (Fn:num->(term)list->term) (f:num)
                     (fargs:(term)list) =
                     (t:term))
            (l:(term)list)
            ==> (termsize:term->num)
                ((Fn:num->(term)list->term) (f:num) (fargs:(term)list)) +
                (termsize:term->num)
                ((Fn:num->(term)list->term) (s:num) (l:(term)list)) =
                (n:num) /\
                (FVT:term->num->bool)
                ((Fn:num->(term)list->term) (f:num) (fargs:(term)list)) =
                {} /\
                (FVT:term->num->bool)
                ((Fn:num->(term)list->term) (s:num) (l:(term)list)) =
                {}
            ==> (Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
                (Fn:num->(term)list->term) (s:num) (l:(term)list) \/
                (Fn:num->(term)list->term) (s:num) (l:(term)list) <<
                (Fn:num->(term)list->term) (f:num) (fargs:(term)list) \/
                (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
                (Fn:num->(term)list->term) (s:num) (l:(term)list) [78]
          by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC [parse_term "g:num"; parse_term "gargs:term list"]),4,10;
        (!(v:num).
             (termsize:term->num)
             ((Fn:num->(term)list->term) (f:num) (fargs:(term)list)) +
             (termsize:term->num) ((V:num->term) (v:num)) =
             (n:num) /\
             (FVT:term->num->bool)
             ((Fn:num->(term)list->term) (f:num) (fargs:(term)list)) =
             {} /\
             (FVT:term->num->bool) ((V:num->term) (v:num)) = {}
             ==> (Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
                 (V:num->term) (v:num) \/
                 (V:num->term) (v:num) <<
                 (Fn:num->(term)list->term) (f:num) (fargs:(term)list) \/
                 (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
                 (V:num->term) (v:num)) /\
        (!(s:num) (l:(term)list).
             (ALL:(term->bool)->(term)list->bool)
             (\(t:term).
                  (termsize:term->num)
                  ((Fn:num->(term)list->term) (f:num)
                  (fargs:(term)list)) +
                  (termsize:term->num) (t:term) =
                  (n:num) /\
                  (FVT:term->num->bool)
                  ((Fn:num->(term)list->term) (f:num)
                  (fargs:(term)list)) =
                  {} /\
                  (FVT:term->num->bool) (t:term) = {}
                  ==> (Fn:num->(term)list->term) (f:num)
                      (fargs:(term)list) <<
                      (t:term) \/
                      (t:term) <<
                      (Fn:num->(term)list->term) (f:num)
                      (fargs:(term)list) \/
                      (Fn:num->(term)list->term) (f:num)
                      (fargs:(term)list) =
                      (t:term))
             (l:(term)list)
             ==> (termsize:term->num)
                 ((Fn:num->(term)list->term) (f:num)
                 (fargs:(term)list)) +
                 (termsize:term->num)
                 ((Fn:num->(term)list->term) (s:num) (l:(term)list)) =
                 (n:num) /\
                 (FVT:term->num->bool)
                 ((Fn:num->(term)list->term) (f:num)
                 (fargs:(term)list)) =
                 {} /\
                 (FVT:term->num->bool)
                 ((Fn:num->(term)list->term) (s:num) (l:(term)list)) =
                 {}
             ==> (Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
                 (Fn:num->(term)list->term) (s:num) (l:(term)list) \/
                 (Fn:num->(term)list->term) (s:num) (l:(term)list) <<
                 (Fn:num->(term)list->term) (f:num) (fargs:(term)list) \/
                 (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
                 (Fn:num->(term)list->term) (s:num) (l:(term)list)) [79]
          by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,9,78;
        !(t:term).
            (termsize:term->num)
            ((Fn:num->(term)list->term) (f:num) (fargs:(term)list)) +
            (termsize:term->num) (t:term) =
            (n:num) /\
            (FVT:term->num->bool)
            ((Fn:num->(term)list->term) (f:num) (fargs:(term)list)) =
            {} /\
            (FVT:term->num->bool) (t:term) = {}
            ==> (Fn:num->(term)list->term) (f:num) (fargs:(term)list) <<
                (t:term) \/
                (t:term) <<
                (Fn:num->(term)list->term) (f:num) (fargs:(term)list) \/
                (Fn:num->(term)list->term) (f:num) (fargs:(term)list) =
                (t:term) [80]
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC term_INDUCT),4,79;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN (K ALL_TAC)),4,80;
      !(s:num) (l:(term)list).
          (ALL:(term->bool)->(term)list->bool)
          (\(s:term).
               !(t:term).
                   (termsize:term->num) (s:term) +
                   (termsize:term->num) (t:term) =
                   (n:num) /\
                   (FVT:term->num->bool) (s:term) = {} /\
                   (FVT:term->num->bool) (t:term) = {}
                   ==> (s:term) << (t:term) \/
                       (t:term) << (s:term) \/
                       (s:term) = (t:term))
          (l:(term)list)
          ==> (!(t:term).
                   (termsize:term->num)
                   ((Fn:num->(term)list->term) (s:num) (l:(term)list)) +
                   (termsize:term->num) (t:term) =
                   (n:num) /\
                   (FVT:term->num->bool)
                   ((Fn:num->(term)list->term) (s:num) (l:(term)list)) =
                   {} /\
                   (FVT:term->num->bool) (t:term) = {}
                   ==> (Fn:num->(term)list->term) (s:num)
                       (l:(term)list) <<
                       (t:term) \/
                       (t:term) <<
                       (Fn:num->(term)list->term) (s:num)
                       (l:(term)list) \/
                       (Fn:num->(term)list->term) (s:num)
                       (l:(term)list) =
                       (t:term)) [81]
        by MIZ3_HOL_BRANCHES [""] 1 (MAP_EVERY X_GEN_TAC [parse_term "f:num"; parse_term "fargs:term list"]),4,7;
      (!(v:num) (t:term).
           (termsize:term->num) ((V:num->term) (v:num)) +
           (termsize:term->num) (t:term) =
           (n:num) /\
           (FVT:term->num->bool) ((V:num->term) (v:num)) = {} /\
           (FVT:term->num->bool) (t:term) = {}
           ==> (V:num->term) (v:num) << (t:term) \/
               (t:term) << (V:num->term) (v:num) \/
               (V:num->term) (v:num) = (t:term)) /\
      (!(s:num) (l:(term)list).
           (ALL:(term->bool)->(term)list->bool)
           (\(s:term).
                !(t:term).
                    (termsize:term->num) (s:term) +
                    (termsize:term->num) (t:term) =
                    (n:num) /\
                    (FVT:term->num->bool) (s:term) = {} /\
                    (FVT:term->num->bool) (t:term) = {}
                    ==> (s:term) << (t:term) \/
                        (t:term) << (s:term) \/
                        (s:term) = (t:term))
           (l:(term)list)
           ==> (!(t:term).
                    (termsize:term->num)
                    ((Fn:num->(term)list->term) (s:num) (l:(term)list)) +
                    (termsize:term->num) (t:term) =
                    (n:num) /\
                    (FVT:term->num->bool)
                    ((Fn:num->(term)list->term) (s:num) (l:(term)list)) =
                    {} /\
                    (FVT:term->num->bool) (t:term) = {}
                    ==> (Fn:num->(term)list->term) (s:num)
                        (l:(term)list) <<
                        (t:term) \/
                        (t:term) <<
                        (Fn:num->(term)list->term) (s:num)
                        (l:(term)list) \/
                        (Fn:num->(term)list->term) (s:num)
                        (l:(term)list) =
                        (t:term))) [82]
        by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),4,6,81;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC term_INDUCT),4,82;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
  !(n:num) (s:term) (t:term).
      (termsize:term->num) (s:term) + (termsize:term->num) (t:term) =
      (n:num) /\
      (FVT:term->num->bool) (s:term) = {} /\
      (FVT:term->num->bool) (t:term) = {}
      ==> (s:term) << (t:term) \/
          (t:term) << (s:term) \/
          (s:term) = (t:term) [83]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC num_WF),2;
qed by MIZ3_HOL_BRANCHES [] 1 (SUBGOAL_THEN
  (parse_term
     "!n s t. (termsize(s) + termsize(t) = n) /\\ (FVT(s) = {}) /\\ (FVT(t) = {})\n             ==> s << t \\/ t << s \\/ (s = t)")
  (fun th -> MESON_TAC [th])),83;
|miz}));;

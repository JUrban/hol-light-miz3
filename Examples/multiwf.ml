(* ========================================================================= *)
(* Part 1: Background theories.                                              *)
(* ========================================================================= *)

let EMPTY_IS_FINITE = Miz3_inline.prove
 (`!s. (s = EMPTY) ==> FINITE s`,
  ("@binding:Examples/multiwf.ml:5:4:EMPTY_IS_FINITE:0", {miz|!(s:?183845->bool).
    (s:?183845->bool) = {}
    ==> (FINITE:(?183845->bool)->bool) (s:?183845->bool) [1] by SIMP_TAC [FINITE_RULES];
|miz}));;

let SING_IS_FINITE = Miz3_inline.prove
 (`!s a. (s = {a}) ==> FINITE s`,
  ("@binding:Examples/multiwf.ml:9:4:SING_IS_FINITE:0", {miz|!(s:?183865->bool) (a:?183865).
    (s:?183865->bool) = {(a:?183865)}
    ==> (FINITE:(?183865->bool)->bool) (s:?183865->bool) [1] by SIMP_TAC [FINITE_INSERT; FINITE_RULES];
|miz}));;

let UNION_NONZERO = Miz3_inline.prove
 (`{a | ~(f a + g a = 0)} = {a | ~(f a = 0)} UNION {a | ~(g a = 0)}`,
  ("@binding:Examples/multiwf.ml:13:4:UNION_NONZERO:0", {miz|parameter f g be ?183929->num;
{(a:?183929) | ~((f:?183929->num) (a:?183929) +
                 (g:?183929->num) (a:?183929) =
                 0)} =
{(a:?183929) | ~((f:?183929->num) (a:?183929) = 0)} UNION
{(a:?183929) | ~((g:?183929->num) (a:?183929) = 0)} [1] by REWRITE_TAC [ADD_EQ_0; EXTENSION; IN_UNION; IN_ELIM_THM; DE_MORGAN_THM];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of type of finite multisets with a few basic operations.       *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("mmember",(11,"right"));;
parse_as_infix("munion",(16,"right"));;
parse_as_infix("mdiff",(18,"left"));;

let multiset_tybij_th = Miz3_inline.prove
 (`?f. FINITE {a:A | ~(f a = 0)}`,
  ("@binding:Examples/multiwf.ml:25:4:multiset_tybij_th:0", {miz|?(f:A->num). (FINITE:(A->bool)->bool) {(a:A) | ~((f:A->num) (a:A) = 0)} [1]
proof
  (FINITE:(A->bool)->bool) {(a:A) | ~((\(a:A). 0) (a:A) = 0)} [2]
    by SIMP_TAC [EMPTY_IS_FINITE; EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY];
qed by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "\\a:A. 0")),2;
|miz}));;

let multiset_tybij = new_type_definition
  "multiset" ("multiset","multiplicity") multiset_tybij_th;;

let mempty = new_definition
  `mempty = multiset (\b. 0)`;;

let mmember = new_definition
  `a mmember M <=> ~(multiplicity M a = 0)`;;

let msing = new_definition
  `msing a = multiset (\b. if b = a then 1 else 0)`;;

let munion = new_definition
  `M munion N = multiset(\b. multiplicity M b + multiplicity N b)`;;

let mdiff = new_definition
  `M mdiff N = multiset(\b. multiplicity M b - multiplicity N b)`;;

(* ------------------------------------------------------------------------- *)
(* Extensionality for multisets.                                             *)
(* ------------------------------------------------------------------------- *)

let MEXTENSION = Miz3_inline.prove
 (`(M = N) = !a. multiplicity M a = multiplicity N a`,
  ("@binding:Examples/multiwf.ml:52:4:MEXTENSION:0", {miz|parameter M N be (?184045)multiset;
((M:(?184045)multiset) = (N:(?184045)multiset)) =
(!(a:?184045).
     (multiplicity:(?184045)multiset->?184045->num)
     (M:(?184045)multiset)
     (a:?184045) =
     (multiplicity:(?184045)multiset->?184045->num)
     (N:(?184045)multiset)
     (a:?184045)) [1]
proof
  ((M:(?184045)multiset) = (N:(?184045)multiset)) =
  (multiplicity:(?184045)multiset->?184045->num) (M:(?184045)multiset) =
  (multiplicity:(?184045)multiset->?184045->num) (N:(?184045)multiset) [2]
    by MESON_TAC [multiset_tybij];
  ((M:(?184045)multiset) = (N:(?184045)multiset)) =
  (\(a:?184045).
       (multiplicity:(?184045)multiset->?184045->num)
       (M:(?184045)multiset)
       (a:?184045)) =
  (\(a:?184045).
       (multiplicity:(?184045)multiset->?184045->num)
       (N:(?184045)multiset)
       (a:?184045)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM FUN_EQ_THM]),3;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Basic properties of multisets.                                            *)
(* ------------------------------------------------------------------------- *)

let MULTIPLICITY_MULTISET = Miz3_inline.prove
 (`FINITE {a | ~(f a = 0)} /\ (f a = y) ==> (multiplicity(multiset f) a = y)`,
  ("@binding:Examples/multiwf.ml:61:4:MULTIPLICITY_MULTISET:0", {miz|parameter f be ?184078->num;
parameter a be ?184078;
parameter y be num;
(FINITE:(?184078->bool)->bool)
{(a:?184078) | ~((f:?184078->num) (a:?184078) = 0)} /\
(f:?184078->num) (a:?184078) = (y:num)
==> (multiplicity:(?184078)multiset->?184078->num)
    ((multiset:(?184078->num)->(?184078)multiset) (f:?184078->num))
    (a:?184078) =
    (y:num) [1] by SIMP_TAC [multiset_tybij];
|miz}));;

let MEMPTY = Miz3_inline.prove
 (`multiplicity mempty a = 0`,
  ("@binding:Examples/multiwf.ml:65:4:MEMPTY:0", {miz|parameter a be ?184094;
(multiplicity:(?184094)multiset->?184094->num)
(mempty:(?184094)multiset)
(a:?184094) =
0 [1]
proof
  (FINITE:(?184094->bool)->bool)
  {(a:?184094) | ~((\(b:?184094). 0) (a:?184094) = 0)} /\
  (\(b:?184094). 0) (a:?184094) = 0 [2]
    by MIZ3_HOL_RAW (fun () -> (fun _ -> (SIMP_TAC [EMPTY_IS_FINITE; EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY])));
  (multiplicity:(?184094)multiset->?184094->num)
  ((multiset:(?184094->num)->(?184094)multiset) (\(b:?184094). 0))
  (a:?184094) =
  0 [3] by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MULTIPLICITY_MULTISET),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [mempty]),3;
|miz}));;

let MSING = Miz3_inline.prove
 (`multiplicity (msing (a:A)) b = if b = a then 1 else 0`,
  ("@binding:Examples/multiwf.ml:70:4:MSING:0", {miz|parameter b a be A;
(multiplicity:(A)multiset->A->num) ((msing:A->(A)multiset) (a:A)) (b:A) =
(if (b:A) = (a:A) then 1 else 0) [1]
proof
  !(x:A). ~((if (x:A) = (a:A) then 1 else 0) = 0) = (x:A) = (a:A) [2]
  proof
    let x be A;
    (x:A) = (a:A) ==> ~(1 = 0) = (T:bool) [3]
    proof
      assume (x:A) = (a:A) [4];
    qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ARITH_EQ]),4;
    ~((x:A) = (a:A)) ==> ~(0 = 0) = (F:bool) [5]
    proof
      assume ~((x:A) = (a:A)) [6];
    qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ARITH_EQ]),6;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,5;
  {(a':A) | ~((if (a':A) = (a:A) then 1 else 0) = 0)} = {(a:A)} [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY]),2;
  ?(a':A).
      {(a':A) | ~((if (a':A) = (a:A) then 1 else 0) = 0)} = {(a':A)} [8]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "a:A")),7;
  (FINITE:(A->bool)->bool)
  {(a':A) | ~((if (a':A) = (a:A) then 1 else 0) = 0)} [9]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SING_IS_FINITE),8;
  (FINITE:(A->bool)->bool)
  {(a':A) | ~((\(b:A). if (b:A) = (a:A) then 1 else 0) (a':A) = 0)} /\
  (\(b:A). if (b:A) = (a:A) then 1 else 0) (b:A) =
  (if (b:A) = (a:A) then 1 else 0) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC []),9;
  (multiplicity:(A)multiset->A->num)
  ((multiset:(A->num)->(A)multiset)
  (\(b:A). if (b:A) = (a:A) then 1 else 0))
  (b:A) =
  (if (b:A) = (a:A) then 1 else 0) [11]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MULTIPLICITY_MULTISET),10;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [msing]),11;
|miz}));;

let MUNION = Miz3_inline.prove
 (`multiplicity (M munion N) a = multiplicity M a + multiplicity N a`,
  ("@binding:Examples/multiwf.ml:77:4:MUNION:0", {miz|parameter M N be (?184121)multiset;
parameter a be ?184121;
(multiplicity:(?184121)multiset->?184121->num)
((M:(?184121)multiset) munion (N:(?184121)multiset))
(a:?184121) =
(multiplicity:(?184121)multiset->?184121->num) (M:(?184121)multiset)
(a:?184121) +
(multiplicity:(?184121)multiset->?184121->num) (N:(?184121)multiset)
(a:?184121) [1]
proof
  (multiplicity:(?184121)multiset->?184121->num)
  ((multiset:(?184121->num)->(?184121)multiset)
  ((multiplicity:(?184121)multiset->?184121->num)
  (M:(?184121)multiset))) =
  (multiplicity:(?184121)multiset->?184121->num) (M:(?184121)multiset) /\
  (multiplicity:(?184121)multiset->?184121->num)
  ((multiset:(?184121->num)->(?184121)multiset)
  ((multiplicity:(?184121)multiset->?184121->num)
  (N:(?184121)multiset))) =
  (multiplicity:(?184121)multiset->?184121->num) (N:(?184121)multiset) [2]
    by REWRITE_TAC [multiset_tybij];
  (multiplicity:(?184121)multiset->?184121->num)
  ((multiset:(?184121->num)->(?184121)multiset)
  (\(a:?184121).
       (multiplicity:(?184121)multiset->?184121->num)
       (M:(?184121)multiset)
       (a:?184121))) =
  (\(a:?184121).
       (multiplicity:(?184121)multiset->?184121->num)
       (M:(?184121)multiset)
       (a:?184121)) /\
  (multiplicity:(?184121)multiset->?184121->num)
  ((multiset:(?184121->num)->(?184121)multiset)
  (\(a:?184121).
       (multiplicity:(?184121)multiset->?184121->num)
       (N:(?184121)multiset)
       (a:?184121))) =
  (\(a:?184121).
       (multiplicity:(?184121)multiset->?184121->num)
       (N:(?184121)multiset)
       (a:?184121)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),2;
  (FINITE:(?184121->bool)->bool)
  {(a:?184121) | ~((multiplicity:(?184121)multiset->?184121->num)
                   (M:(?184121)multiset)
                   (a:?184121) =
                   0)} /\
  (FINITE:(?184121->bool)->bool)
  {(a:?184121) | ~((multiplicity:(?184121)multiset->?184121->num)
                   (N:(?184121)multiset)
                   (a:?184121) =
                   0)} [4]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [multiset_tybij]),3;
  (FINITE:(?184121->bool)->bool)
  {(a:?184121) | ~((\(b:?184121).
                        (multiplicity:(?184121)multiset->?184121->num)
                        (M:(?184121)multiset)
                        (b:?184121) +
                        (multiplicity:(?184121)multiset->?184121->num)
                        (N:(?184121)multiset)
                        (b:?184121))
                   (a:?184121) =
                   0)} /\
  (\(b:?184121).
       (multiplicity:(?184121)multiset->?184121->num)
       (M:(?184121)multiset)
       (b:?184121) +
       (multiplicity:(?184121)multiset->?184121->num)
       (N:(?184121)multiset)
       (b:?184121))
  (a:?184121) =
  (multiplicity:(?184121)multiset->?184121->num) (M:(?184121)multiset)
  (a:?184121) +
  (multiplicity:(?184121)multiset->?184121->num) (N:(?184121)multiset)
  (a:?184121) [5]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [UNION_NONZERO; FINITE_UNION])),4;
  (multiplicity:(?184121)multiset->?184121->num)
  ((multiset:(?184121->num)->(?184121)multiset)
  (\(b:?184121).
       (multiplicity:(?184121)multiset->?184121->num)
       (M:(?184121)multiset)
       (b:?184121) +
       (multiplicity:(?184121)multiset->?184121->num)
       (N:(?184121)multiset)
       (b:?184121)))
  (a:?184121) =
  (multiplicity:(?184121)multiset->?184121->num) (M:(?184121)multiset)
  (a:?184121) +
  (multiplicity:(?184121)multiset->?184121->num) (N:(?184121)multiset)
  (a:?184121) [6]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MULTIPLICITY_MULTISET),5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [munion]),6;
|miz}));;

let MDIFF = Miz3_inline.prove
 (`multiplicity (M mdiff N) (a:A) = multiplicity M a - multiplicity N a`,
  ("@binding:Examples/multiwf.ml:83:4:MDIFF:0", {miz|parameter M N be (A)multiset;
parameter a be A;
(multiplicity:(A)multiset->A->num)
((M:(A)multiset) mdiff (N:(A)multiset))
(a:A) =
(multiplicity:(A)multiset->A->num) (M:(A)multiset) (a:A) -
(multiplicity:(A)multiset->A->num) (N:(A)multiset) (a:A) [1]
proof
  !(x:A).
      ~((multiplicity:(A)multiset->A->num) (M:(A)multiset) (x:A) -
        (multiplicity:(A)multiset->A->num) (N:(A)multiset) (x:A) =
        0)
      ==> ~((multiplicity:(A)multiset->A->num) (M:(A)multiset) (x:A) =
            0) [2] by ARITH_TAC;
  (multiplicity:(A)multiset->A->num)
  ((multiset:(A->num)->(A)multiset)
  ((multiplicity:(A)multiset->A->num) (M:(A)multiset))) =
  (multiplicity:(A)multiset->A->num) (M:(A)multiset) /\
  (!(x:A).
       ~((multiplicity:(A)multiset->A->num) (M:(A)multiset) (x:A) -
         (multiplicity:(A)multiset->A->num) (N:(A)multiset) (x:A) =
         0)
       ==> ~((multiplicity:(A)multiset->A->num) (M:(A)multiset) (x:A) =
             0)) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [multiset_tybij]),2;
  (multiplicity:(A)multiset->A->num)
  ((multiset:(A->num)->(A)multiset)
  (\(a:A). (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a:A))) =
  (\(a:A). (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a:A)) /\
  (!(x:A).
       ~((multiplicity:(A)multiset->A->num) (M:(A)multiset) (x:A) -
         (multiplicity:(A)multiset->A->num) (N:(A)multiset) (x:A) =
         0)
       ==> ~((multiplicity:(A)multiset->A->num) (M:(A)multiset) (x:A) =
             0)) [4]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),3;
  ((((/\) :bool->bool->bool)
    ((FINITE :(A->bool)->bool)
     ((GSPEC :(A->bool)->A->bool)
      (\(v :A).
       (((?) :(A->bool)->bool)
        (\(a :A).
         ((((SETSPEC :A->bool->A->bool) (v :A))
           (((~) :bool->bool)
            ((((=) :num->num->bool)
              (((multiplicity :(A)multiset->A->num) (M :(A)multiset))
               (a :A))) ((NUMERAL :num->num) (_0 :num))))) (a :A))))))))
   ((((SUBSET) :(A->bool)->(A->bool)->bool)
     ((GSPEC :(A->bool)->A->bool)
      (\(v :A).
       (((?) :(A->bool)->bool)
        (\(a :A).
         ((((SETSPEC :A->bool->A->bool) (v :A))
           (((~) :bool->bool)
            ((((=) :num->num->bool)
              ((((-) :num->num->num)
                (((multiplicity :(A)multiset->A->num) (M :(A)multiset))
                 (a :A)))
               (((multiplicity :(A)multiset->A->num) (N :(A)multiset))
                (a :A)))) ((NUMERAL :num->num) (_0 :num))))) (a :A)))))))
    ((GSPEC :(A->bool)->A->bool)
     (\(v :A).
      (((?) :(A->bool)->bool)
       (\(a :A).
        ((((SETSPEC :A->bool->A->bool) (v :A))
          (((~) :bool->bool)
           ((((=) :num->num->bool)
             (((multiplicity :(A)multiset->A->num) (M :(A)multiset))
              (a :A))) ((NUMERAL :num->num) (_0 :num))))) (a :A)))))))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [SUBSET; IN_ELIM_THM; multiset_tybij]),4;
  ?(t:A->bool).
      (FINITE:(A->bool)->bool) (t:A->bool) /\
      {(a:A) | ~((multiplicity:(A)multiset->A->num) (M:(A)multiset)
                 (a:A) -
                 (multiplicity:(A)multiset->A->num) (N:(A)multiset)
                 (a:A) =
                 0)} SUBSET
      (t:A->bool) [6]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "{a:A | ~(multiplicity M a = 0)}")),5;
  (FINITE:(A->bool)->bool)
  {(a:A) | ~((multiplicity:(A)multiset->A->num) (M:(A)multiset) (a:A) -
             (multiplicity:(A)multiset->A->num) (N:(A)multiset) (a:A) =
             0)} [7]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_SUBSET),6;
  (FINITE:(A->bool)->bool)
  {(a:A) | ~((\(b:A).
                  (multiplicity:(A)multiset->A->num) (M:(A)multiset)
                  (b:A) -
                  (multiplicity:(A)multiset->A->num) (N:(A)multiset)
                  (b:A))
             (a:A) =
             0)} /\
  (\(b:A).
       (multiplicity:(A)multiset->A->num) (M:(A)multiset) (b:A) -
       (multiplicity:(A)multiset->A->num) (N:(A)multiset) (b:A))
  (a:A) =
  (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a:A) -
  (multiplicity:(A)multiset->A->num) (N:(A)multiset) (a:A) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC []),7;
  (multiplicity:(A)multiset->A->num)
  ((multiset:(A->num)->(A)multiset)
  (\(b:A).
       (multiplicity:(A)multiset->A->num) (M:(A)multiset) (b:A) -
       (multiplicity:(A)multiset->A->num) (N:(A)multiset) (b:A)))
  (a:A) =
  (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a:A) -
  (multiplicity:(A)multiset->A->num) (N:(A)multiset) (a:A) [9]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC MULTIPLICITY_MULTISET),8;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [mdiff]),9;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Some trivial properties of multisets that we use later.                   *)
(* ------------------------------------------------------------------------- *)

let MUNION_MEMPTY = Miz3_inline.prove
 (`~(M munion (msing(a:A)) = mempty)`,
  ("@binding:Examples/multiwf.ml:96:4:MUNION_MEMPTY:0", {miz|parameter M be (A)multiset;
parameter a be A;
~((M:(A)multiset) munion (msing:A->(A)multiset) (a:A) =
  (mempty:(A)multiset)) [1]
proof
  (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a:A) +
  (if (a:A) = (a:A) then 1 else 0) =
  0
  ==> (F:bool) [2] by REWRITE_TAC [ADD_EQ_0; ARITH_EQ];
  ~(!(a':A).
        (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a':A) +
        (if (a':A) = (a:A) then 1 else 0) =
        0) [3]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "a:A")))),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [MEXTENSION; MEMPTY; MSING; MUNION]),3;
|miz}));;

let MMEMBER_MUNION = Miz3_inline.prove
 (`x mmember (M munion N) <=> x mmember M \/ x mmember N`,
  ("@binding:Examples/multiwf.ml:102:4:MMEMBER_MUNION:0", {miz|parameter M N be (?184197)multiset;
parameter x be ?184197;
((x:?184197) mmember
 (M:(?184197)multiset) munion (N:(?184197)multiset)) =
((x:?184197) mmember (M:(?184197)multiset) \/
 (x:?184197) mmember (N:(?184197)multiset)) [1] by REWRITE_TAC [mmember; MUNION; ADD_EQ_0; DE_MORGAN_THM];
|miz}));;

let MMEMBER_MSING = Miz3_inline.prove
 (`x mmember (msing a) <=> (x = a)`,
  ("@binding:Examples/multiwf.ml:106:4:MMEMBER_MSING:0", {miz|parameter x a be ?184207;
((x:?184207) mmember (msing:?184207->(?184207)multiset) (a:?184207)) =
(x:?184207) =
(a:?184207) [1]
proof
  (x:?184207) = (a:?184207) ==> ~(1 = 0) = (T:bool) [2]
  proof
    assume (x:?184207) = (a:?184207) [3];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ARITH_EQ]),3;
  ~((x:?184207) = (a:?184207)) ==> ~(0 = 0) = (F:bool) [4]
  proof
    assume ~((x:?184207) = (a:?184207)) [5];
  qed by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [ARITH_EQ]),5;
  ~((if (x:?184207) = (a:?184207) then 1 else 0) = 0) =
  (x:?184207) =
  (a:?184207) [6] by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [mmember; MSING]),6;
|miz}));;

let MUNION_EMPTY = Miz3_inline.prove
 (`M munion mempty = M`,
  ("@binding:Examples/multiwf.ml:110:4:MUNION_EMPTY:0", {miz|parameter M be (?184217)multiset;
(M:(?184217)multiset) munion (mempty:(?184217)multiset) =
(M:(?184217)multiset) [1] by REWRITE_TAC [MEXTENSION; MUNION; MEMPTY; ADD_CLAUSES];
|miz}));;

let MUNION_ASSOC = Miz3_inline.prove
 (`M1 munion (M2 munion M3) = (M1 munion M2) munion M3`,
  ("@binding:Examples/multiwf.ml:114:4:MUNION_ASSOC:0", {miz|parameter M1 M2 M3 be (?184233)multiset;
(M1:(?184233)multiset) munion
(M2:(?184233)multiset) munion
(M3:(?184233)multiset) =
((M1:(?184233)multiset) munion (M2:(?184233)multiset)) munion
(M3:(?184233)multiset) [1] by REWRITE_TAC [MEXTENSION; MUNION; ADD_ASSOC];
|miz}));;

let MUNION_AC = Miz3_inline.prove
 (`(M1 munion M2 = M2 munion M1) /\
   ((M1 munion M2) munion M3 = M1 munion M2 munion M3) /\
   (M1 munion M2 munion M3 = M2 munion M1 munion M3)`,
  ("@binding:Examples/multiwf.ml:118:4:MUNION_AC:0", {miz|parameter M2 M1 M3 be (?184277)multiset;
(M1:(?184277)multiset) munion (M2:(?184277)multiset) =
(M2:(?184277)multiset) munion (M1:(?184277)multiset) /\
((M1:(?184277)multiset) munion (M2:(?184277)multiset)) munion
(M3:(?184277)multiset) =
(M1:(?184277)multiset) munion
(M2:(?184277)multiset) munion
(M3:(?184277)multiset) /\
(M1:(?184277)multiset) munion
(M2:(?184277)multiset) munion
(M3:(?184277)multiset) =
(M2:(?184277)multiset) munion
(M1:(?184277)multiset) munion
(M3:(?184277)multiset) [1] by REWRITE_TAC [MEXTENSION; MUNION; ADD_AC];
|miz}));;

let MUNION_11 = Miz3_inline.prove
 (`(M1 munion N = M2 munion N) <=> (M1 = M2)`,
  ("@binding:Examples/multiwf.ml:124:4:MUNION_11:0", {miz|parameter N M1 M2 be (?184289)multiset;
((M1:(?184289)multiset) munion (N:(?184289)multiset) =
 (M2:(?184289)multiset) munion (N:(?184289)multiset)) =
(M1:(?184289)multiset) =
(M2:(?184289)multiset) [1] by REWRITE_TAC [MEXTENSION; MUNION; EQ_ADD_RCANCEL];
|miz}));;

let MUNION_INUNION = Miz3_inline.prove
 (`a mmember (M munion (msing b)) /\ ~(b = a) ==> a mmember M`,
  ("@binding:Examples/multiwf.ml:128:4:MUNION_INUNION:0", {miz|parameter b a be ?184311;
parameter M be (?184311)multiset;
(a:?184311) mmember
(M:(?184311)multiset) munion
(msing:?184311->(?184311)multiset) (b:?184311) /\
~((b:?184311) = (a:?184311))
==> (a:?184311) mmember (M:(?184311)multiset) [1]
proof
  (a:?184311) = (b:?184311)
  ==> ~((multiplicity:(?184311)multiset->?184311->num)
        (M:(?184311)multiset)
        (a:?184311) =
        0 /\
        1 = 0) /\
      ~((b:?184311) = (a:?184311))
  ==> ~((multiplicity:(?184311)multiset->?184311->num)
        (M:(?184311)multiset)
        (a:?184311) =
        0) [2]
  proof
    assume (a:?184311) = (b:?184311) [3];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ARITH_EQ]),3;
  ~((a:?184311) = (b:?184311))
  ==> ~((multiplicity:(?184311)multiset->?184311->num)
        (M:(?184311)multiset)
        (a:?184311) =
        0 /\
        0 = 0) /\
      ~((b:?184311) = (a:?184311))
  ==> ~((multiplicity:(?184311)multiset->?184311->num)
        (M:(?184311)multiset)
        (a:?184311) =
        0) [4]
  proof
    assume ~((a:?184311) = (b:?184311)) [5];
  qed by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [ARITH_EQ]),5;
  ~((multiplicity:(?184311)multiset->?184311->num)
    (M:(?184311)multiset)
    (a:?184311) =
    0 /\
    (if (a:?184311) = (b:?184311) then 1 else 0) = 0) /\
  ~((b:?184311) = (a:?184311))
  ==> ~((multiplicity:(?184311)multiset->?184311->num)
        (M:(?184311)multiset)
        (a:?184311) =
        0) [6] by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,4;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [mmember; MUNION; MSING; ADD_EQ_0]),6;
|miz}));;

let MMEMBER_MDIFF = Miz3_inline.prove
 (`(a:A) mmember M ==> (M = (M mdiff (msing a)) munion (msing a))`,
  ("@binding:Examples/multiwf.ml:133:4:MMEMBER_MDIFF:0", {miz|parameter M be (A)multiset;
parameter a be A;
(a:A) mmember (M:(A)multiset)
==> (M:(A)multiset) =
    (M:(A)multiset) mdiff (msing:A->(A)multiset) (a:A) munion
    (msing:A->(A)multiset) (a:A) [1]
proof
  !(a':A).
      ~((multiplicity:(A)multiset->A->num) (M:(A)multiset) (a:A) = 0)
      ==> (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a':A) =
          (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a':A) -
          (if (a':A) = (a:A) then 1 else 0) +
          (if (a':A) = (a:A) then 1 else 0) [2]
  proof
    let a' be A;
    assume ~((multiplicity:(A)multiset->A->num) (M:(A)multiset) (a:A) =
             0) [3];
    (a':A) = (a:A)
    ==> (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a':A) =
        (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a':A) - 1 +
        1 [4]
    proof
      assume (a':A) = (a:A) [5];
      ~((multiplicity:(A)multiset->A->num) (M:(A)multiset) (a:A) = 0)
      ==> (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a:A) =
          (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a:A) - 1 +
          1 [6] by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),5;
      (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a:A) =
      (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a:A) - 1 + 1 [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "~(multiplicity M (a:A) = 0)")),3,5,6;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,5,7;
    ~((a':A) = (a:A))
    ==> (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a':A) =
        (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a':A) - 0 +
        0 [8]
    proof
      assume ~((a':A) = (a:A)) [9];
      ~((multiplicity:(A)multiset->A->num) (M:(A)multiset) (a:A) = 0)
      ==> (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a':A) =
          (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a':A) - 0 +
          0 [10] by MIZ3_HOL_CONTEXT [""] (ARITH_TAC),9;
      (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a':A) =
      (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a':A) - 0 + 0 [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (UNDISCH_TAC (parse_term "~(multiplicity M (a:A) = 0)")),3,9,10;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),3,9,11;
  qed by MIZ3_HOL_BRANCHES [""] 2 (COND_CASES_TAC),3,4,8;
  ~((multiplicity:(A)multiset->A->num) (M:(A)multiset) (a:A) = 0)
  ==> (!(a':A).
           (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a':A) =
           (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a':A) -
           (if (a':A) = (a:A) then 1 else 0) +
           (if (a':A) = (a:A) then 1 else 0)) [12]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [mmember; MEXTENSION; MUNION; MDIFF; MSING]),12;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Induction principle for multisets.                                        *)
(* ------------------------------------------------------------------------- *)

let MULTISET_INDUCT_LEMMA1 = Miz3_inline.prove
 (`(!M. ({a | ~(multiplicity M a = 0)} SUBSET s) ==> P M) /\
   (!a:A M. P M ==> P (M munion (msing a)))
   ==> !n M. (multiplicity M a = n) /\
             {a:A | ~(multiplicity M a = 0)} SUBSET (a INSERT s)
             ==> P M`,
  ("@binding:Examples/multiwf.ml:143:4:MULTISET_INDUCT_LEMMA1:0", {miz|parameter a be A;
parameter s be A->bool;
parameter P be (A)multiset->bool;
((((==>) :bool->bool->bool)
  ((((/\) :bool->bool->bool)
    (((!) :((A)multiset->bool)->bool)
     (\(M :(A)multiset).
      ((((==>) :bool->bool->bool)
        ((((SUBSET) :(A->bool)->(A->bool)->bool)
          ((GSPEC :(A->bool)->A->bool)
           (\(v :A).
            (((?) :(A->bool)->bool)
             (\(a :A).
              ((((SETSPEC :A->bool->A->bool) (v :A))
                (((~) :bool->bool)
                 ((((=) :num->num->bool)
                   (((multiplicity :(A)multiset->A->num)
                     (M :(A)multiset)) (a :A)))
                  ((NUMERAL :num->num) (_0 :num))))) (a :A)))))))
         (s :A->bool))) ((P :(A)multiset->bool) (M :(A)multiset))))))
   (((!) :(A->bool)->bool)
    (\(a :A).
     (((!) :((A)multiset->bool)->bool)
      (\(M :(A)multiset).
       ((((==>) :bool->bool->bool)
         ((P :(A)multiset->bool) (M :(A)multiset)))
        ((P :(A)multiset->bool)
         ((((munion) :(A)multiset->(A)multiset->(A)multiset)
           (M :(A)multiset)) ((msing :A->(A)multiset) (a :A)))))))))))
 (((!) :(num->bool)->bool)
  (\(n :num).
   (((!) :((A)multiset->bool)->bool)
    (\(M :(A)multiset).
     ((((==>) :bool->bool->bool)
       ((((/\) :bool->bool->bool)
         ((((=) :num->num->bool)
           (((multiplicity :(A)multiset->A->num) (M :(A)multiset))
            (a :A))) (n :num)))
        ((((SUBSET) :(A->bool)->(A->bool)->bool)
          ((GSPEC :(A->bool)->A->bool)
           (\(v :A).
            (((?) :(A->bool)->bool)
             (\(a :A).
              ((((SETSPEC :A->bool->A->bool) (v :A))
                (((~) :bool->bool)
                 ((((=) :num->num->bool)
                   (((multiplicity :(A)multiset->A->num)
                     (M :(A)multiset)) (a :A)))
                  ((NUMERAL :num->num) (_0 :num))))) (a :A)))))))
         ((((INSERT) :A->(A->bool)->A->bool) (a :A)) (s :A->bool)))))
      ((P :(A)multiset->bool) (M :(A)multiset)))))))) [1]
proof
  ((((==>) :bool->bool->bool)
    (((!) :(A->bool)->bool)
     (\(a :A).
      (((!) :((A)multiset->bool)->bool)
       (\(M :(A)multiset).
        ((((==>) :bool->bool->bool)
          ((P :(A)multiset->bool) (M :(A)multiset)))
         ((P :(A)multiset->bool)
          ((((munion) :(A)multiset->(A)multiset->(A)multiset)
            (M :(A)multiset)) ((msing :A->(A)multiset) (a :A))))))))))
   ((((==>) :bool->bool->bool)
     (((!) :((A)multiset->bool)->bool)
      (\(M :(A)multiset).
       ((((==>) :bool->bool->bool)
         ((((SUBSET) :(A->bool)->(A->bool)->bool)
           ((GSPEC :(A->bool)->A->bool)
            (\(v :A).
             (((?) :(A->bool)->bool)
              (\(a :A).
               ((((SETSPEC :A->bool->A->bool) (v :A))
                 (((~) :bool->bool)
                  ((((=) :num->num->bool)
                    (((multiplicity :(A)multiset->A->num)
                      (M :(A)multiset)) (a :A)))
                   ((NUMERAL :num->num) (_0 :num))))) (a :A)))))))
          (s :A->bool))) ((P :(A)multiset->bool) (M :(A)multiset))))))
    (((!) :(num->bool)->bool)
     (\(n :num).
      (((!) :((A)multiset->bool)->bool)
       (\(M :(A)multiset).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((=) :num->num->bool)
              (((multiplicity :(A)multiset->A->num) (M :(A)multiset))
               (a :A))) (n :num)))
           ((((SUBSET) :(A->bool)->(A->bool)->bool)
             ((GSPEC :(A->bool)->A->bool)
              (\(v :A).
               (((?) :(A->bool)->bool)
                (\(a :A).
                 ((((SETSPEC :A->bool->A->bool) (v :A))
                   (((~) :bool->bool)
                    ((((=) :num->num->bool)
                      (((multiplicity :(A)multiset->A->num)
                        (M :(A)multiset)) (a :A)))
                     ((NUMERAL :num->num) (_0 :num))))) (a :A)))))))
            ((((INSERT) :A->(A->bool)->A->bool) (a :A)) (s :A->bool)))))
         ((P :(A)multiset->bool) (M :(A)multiset))))))))) [2]
  proof
    assume !(a:A) (M:(A)multiset).
               (P:(A)multiset->bool) (M:(A)multiset)
               ==> (P:(A)multiset->bool)
                   ((M:(A)multiset) munion
                    (msing:A->(A)multiset) (a:A)) [3];
    assume !(M:(A)multiset).
               {(a:A) | ~((multiplicity:(A)multiset->A->num)
                          (M:(A)multiset)
                          (a:A) =
                          0)} SUBSET
               (s:A->bool)
               ==> (P:(A)multiset->bool) (M:(A)multiset) [4];
    !(M:(A)multiset).
        {(a:A) | ~((multiplicity:(A)multiset->A->num) (M:(A)multiset)
                   (a:A) =
                   0)} SUBSET
        (a:A) INSERT (s:A->bool)
        ==> (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a:A) =
            0
        ==> (P:(A)multiset->bool) (M:(A)multiset) [5]
    proof
      let M be (A)multiset;
      assume {(a:A) | ~((multiplicity:(A)multiset->A->num)
                        (M:(A)multiset)
                        (a:A) =
                        0)} SUBSET
             (a:A) INSERT (s:A->bool) [6];
      assume (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a:A) =
             0 [7];
      (!(x:A).
           ~((multiplicity:(A)multiset->A->num) (M:(A)multiset) (x:A) =
             0)
           ==> (x:A) = (a:A) \/ (x:A) IN (s:A->bool))
      ==> (!(x:A).
               ~((multiplicity:(A)multiset->A->num) (M:(A)multiset)
                 (x:A) =
                 0)
               ==> (x:A) IN (s:A->bool)) [8]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),3,7;
      ((((==>) :bool->bool->bool)
        ((((SUBSET) :(A->bool)->(A->bool)->bool)
          ((GSPEC :(A->bool)->A->bool)
           (\(v :A).
            (((?) :(A->bool)->bool)
             (\(a :A).
              ((((SETSPEC :A->bool->A->bool) (v :A))
                (((~) :bool->bool)
                 ((((=) :num->num->bool)
                   (((multiplicity :(A)multiset->A->num)
                     (M :(A)multiset)) (a :A)))
                  ((NUMERAL :num->num) (_0 :num))))) (a :A)))))))
         ((((INSERT) :A->(A->bool)->A->bool) (a :A)) (s :A->bool))))
       ((((SUBSET) :(A->bool)->(A->bool)->bool)
         ((GSPEC :(A->bool)->A->bool)
          (\(v :A).
           (((?) :(A->bool)->bool)
            (\(a :A).
             ((((SETSPEC :A->bool->A->bool) (v :A))
               (((~) :bool->bool)
                ((((=) :num->num->bool)
                  (((multiplicity :(A)multiset->A->num)
                    (M :(A)multiset)) (a :A)))
                 ((NUMERAL :num->num) (_0 :num))))) (a :A)))))))
        (s :A->bool))) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM; IN_INSERT]),3,7,8;
      {(a:A) | ~((multiplicity:(A)multiset->A->num) (M:(A)multiset)
                 (a:A) =
                 0)} SUBSET
      (s:A->bool) [10]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (UNDISCH_TAC
  (parse_term "{a:A | ~(multiplicity M a = 0)} SUBSET (a INSERT s)")),3,7,6,9;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),4,3,7,6,10;
    !(M:(A)multiset).
        (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a:A) = 0 /\
        {(a:A) | ~((multiplicity:(A)multiset->A->num) (M:(A)multiset)
                   (a:A) =
                   0)} SUBSET
        (a:A) INSERT (s:A->bool)
        ==> (P:(A)multiset->bool) (M:(A)multiset) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),4,3,5;
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((==>) :bool->bool->bool)
        (((!) :((A)multiset->bool)->bool)
         (\(M :(A)multiset).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((=) :num->num->bool)
                (((multiplicity :(A)multiset->A->num) (M :(A)multiset))
                 (a :A))) (n :num)))
             ((((SUBSET) :(A->bool)->(A->bool)->bool)
               ((GSPEC :(A->bool)->A->bool)
                (\(v :A).
                 (((?) :(A->bool)->bool)
                  (\(a :A).
                   ((((SETSPEC :A->bool->A->bool) (v :A))
                     (((~) :bool->bool)
                      ((((=) :num->num->bool)
                        (((multiplicity :(A)multiset->A->num)
                          (M :(A)multiset)) (a :A)))
                       ((NUMERAL :num->num) (_0 :num))))) (a :A)))))))
              ((((INSERT) :A->(A->bool)->A->bool) (a :A)) (s :A->bool)))))
           ((P :(A)multiset->bool) (M :(A)multiset))))))
       (((!) :((A)multiset->bool)->bool)
        (\(M :(A)multiset).
         ((((==>) :bool->bool->bool)
           ((((/\) :bool->bool->bool)
             ((((=) :num->num->bool)
               (((multiplicity :(A)multiset->A->num) (M :(A)multiset))
                (a :A))) ((SUC :num->num) (n :num))))
            ((((SUBSET) :(A->bool)->(A->bool)->bool)
              ((GSPEC :(A->bool)->A->bool)
               (\(v :A).
                (((?) :(A->bool)->bool)
                 (\(a :A).
                  ((((SETSPEC :A->bool->A->bool) (v :A))
                    (((~) :bool->bool)
                     ((((=) :num->num->bool)
                       (((multiplicity :(A)multiset->A->num)
                         (M :(A)multiset)) (a :A)))
                      ((NUMERAL :num->num) (_0 :num))))) (a :A)))))))
             ((((INSERT) :A->(A->bool)->A->bool) (a :A)) (s :A->bool)))))
          ((P :(A)multiset->bool) (M :(A)multiset)))))))) [12]
    proof
      let n be num;
      assume !(M:(A)multiset).
                 (multiplicity:(A)multiset->A->num) (M:(A)multiset)
                 (a:A) =
                 (n:num) /\
                 {(a:A) | ~((multiplicity:(A)multiset->A->num)
                            (M:(A)multiset)
                            (a:A) =
                            0)} SUBSET
                 (a:A) INSERT (s:A->bool)
                 ==> (P:(A)multiset->bool) (M:(A)multiset) [13];
      !(M:(A)multiset).
          {(a:A) | ~((multiplicity:(A)multiset->A->num) (M:(A)multiset)
                     (a:A) =
                     0)} SUBSET
          (a:A) INSERT (s:A->bool)
          ==> (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a:A) =
              (SUC:num->num) (n:num)
          ==> (P:(A)multiset->bool) (M:(A)multiset) [14]
      proof
        let M be (A)multiset;
        assume {(a:A) | ~((multiplicity:(A)multiset->A->num)
                          (M:(A)multiset)
                          (a:A) =
                          0)} SUBSET
               (a:A) INSERT (s:A->bool) [15];
        assume (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a:A) =
               (SUC:num->num) (n:num) [16];
        (a:A) mmember (M:(A)multiset) [17]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [mmember; NOT_SUC]),4,3,13,16,15;
        (M:(A)multiset) =
        (M:(A)multiset) mdiff (msing:A->(A)multiset) (a:A) munion
        (msing:A->(A)multiset) (a:A) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC MMEMBER_MDIFF),4,3,13,16,15,17;
        ((((/\) :bool->bool->bool)
          ((((SUBSET) :(A->bool)->(A->bool)->bool)
            ((GSPEC :(A->bool)->A->bool)
             (\(v :A).
              (((?) :(A->bool)->bool)
               (\(a' :A).
                ((((SETSPEC :A->bool->A->bool) (v :A))
                  (((~) :bool->bool)
                   ((((=) :num->num->bool)
                     ((((-) :num->num->num)
                       (((multiplicity :(A)multiset->A->num)
                         (M :(A)multiset)) (a' :A)))
                      ((((COND :bool->num->num->num)
                         ((((=) :A->A->bool) (a' :A)) (a :A)))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))
                       ((NUMERAL :num->num) (_0 :num)))))
                    ((NUMERAL :num->num) (_0 :num))))) (a' :A)))))))
           ((GSPEC :(A->bool)->A->bool)
            (\(v :A).
             (((?) :(A->bool)->bool)
              (\(a :A).
               ((((SETSPEC :A->bool->A->bool) (v :A))
                 (((~) :bool->bool)
                  ((((=) :num->num->bool)
                    (((multiplicity :(A)multiset->A->num)
                      (M :(A)multiset)) (a :A)))
                   ((NUMERAL :num->num) (_0 :num))))) (a :A))))))))
         ((((SUBSET) :(A->bool)->(A->bool)->bool)
           ((GSPEC :(A->bool)->A->bool)
            (\(v :A).
             (((?) :(A->bool)->bool)
              (\(a :A).
               ((((SETSPEC :A->bool->A->bool) (v :A))
                 (((~) :bool->bool)
                  ((((=) :num->num->bool)
                    (((multiplicity :(A)multiset->A->num)
                      (M :(A)multiset)) (a :A)))
                   ((NUMERAL :num->num) (_0 :num))))) (a :A)))))))
          ((((INSERT) :A->(A->bool)->A->bool) (a :A)) (s :A->bool)))) [19]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_SIMP_TAC [SUBSET; IN_ELIM_THM; CONTRAPOS_THM; SUB_0]),4,3,13,16,15;
        ?(t:A->bool).
            {(a':A) | ~((multiplicity:(A)multiset->A->num)
                        (M:(A)multiset)
                        (a':A) -
                        (if (a':A) = (a:A) then 1 else 0) =
                        0)} SUBSET
            (t:A->bool) /\
            (t:A->bool) SUBSET (a:A) INSERT (s:A->bool) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "{a:A | ~(multiplicity M a = 0)}")),4,3,13,16,15,19;
        {(a':A) | ~((multiplicity:(A)multiset->A->num) (M:(A)multiset)
                    (a':A) -
                    (if (a':A) = (a:A) then 1 else 0) =
                    0)} SUBSET
        (a:A) INSERT (s:A->bool) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC SUBSET_TRANS),4,3,13,16,15,20;
        (multiplicity:(A)multiset->A->num)
        ((M:(A)multiset) mdiff (msing:A->(A)multiset) (a:A))
        (a:A) =
        (n:num) /\
        {(a':A) | ~((multiplicity:(A)multiset->A->num)
                    ((M:(A)multiset) mdiff
                     (msing:A->(A)multiset) (a:A))
                    (a':A) =
                    0)} SUBSET
        (a:A) INSERT (s:A->bool) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MDIFF; MSING; ARITH_RULE (parse_term "SUC n - 1 = n")]),4,3,13,16,15,21;
        (P:(A)multiset->bool)
        ((M:(A)multiset) mdiff (msing:A->(A)multiset) (a:A) munion
         (msing:A->(A)multiset) (a:A)) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY ((o) MATCH_MP_TAC ASSUME)
  [parse_term "!a:A M. P M ==> P (M munion msing a)";
  parse_term
    "!M. (multiplicity M a = n) /\\\n           {a:A | ~(multiplicity M a = 0)} SUBSET (a INSERT s)\n           ==> P M"]),4,3,13,16,15,22;
      qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "M = (M mdiff (msing(a:A))) munion (msing a)")
  SUBST1_TAC),4,3,13,16,15,18,23;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REPEAT STRIP_TAC),4,3,13,14;
  qed by MIZ3_HOL_BRANCHES [""; ""] 2 (INDUCT_TAC),4,3,11,12;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let MULTISET_INDUCT_LEMMA2 = Miz3_inline.prove
 (`P mempty /\
   (!a:A M. P M ==> P (M munion (msing a)))
   ==> !s. FINITE s ==> !M. {a:A | ~(multiplicity M a = 0)} SUBSET s ==> P M`,
  ("@binding:Examples/multiwf.ml:166:4:MULTISET_INDUCT_LEMMA2:0", {miz|parameter P be (A)multiset->bool;
(P:(A)multiset->bool) (mempty:(A)multiset) /\
(!(a:A) (M:(A)multiset).
     (P:(A)multiset->bool) (M:(A)multiset)
     ==> (P:(A)multiset->bool)
         ((M:(A)multiset) munion (msing:A->(A)multiset) (a:A)))
==> (!(s:A->bool).
         (FINITE:(A->bool)->bool) (s:A->bool)
         ==> (!(M:(A)multiset).
                  {(a:A) | ~((multiplicity:(A)multiset->A->num)
                             (M:(A)multiset)
                             (a:A) =
                             0)} SUBSET
                  (s:A->bool)
                  ==> (P:(A)multiset->bool) (M:(A)multiset))) [1]
proof
  (!(a:A) (M:(A)multiset).
       (P:(A)multiset->bool) (M:(A)multiset)
       ==> (P:(A)multiset->bool)
           ((M:(A)multiset) munion (msing:A->(A)multiset) (a:A)))
  ==> (P:(A)multiset->bool) (mempty:(A)multiset)
  ==> (!(s:A->bool).
           (FINITE:(A->bool)->bool) (s:A->bool)
           ==> (!(M:(A)multiset).
                    {(a:A) | ~((multiplicity:(A)multiset->A->num)
                               (M:(A)multiset)
                               (a:A) =
                               0)} SUBSET
                    (s:A->bool)
                    ==> (P:(A)multiset->bool) (M:(A)multiset))) [2]
  proof
    assume !(a:A) (M:(A)multiset).
               (P:(A)multiset->bool) (M:(A)multiset)
               ==> (P:(A)multiset->bool)
                   ((M:(A)multiset) munion
                    (msing:A->(A)multiset) (a:A)) [3];
    assume (P:(A)multiset->bool) (mempty:(A)multiset) [4];
    !(M:(A)multiset).
        (!(x:A).
             (multiplicity:(A)multiset->A->num) (M:(A)multiset) (x:A) =
             0)
        ==> (P:(A)multiset->bool) (M:(A)multiset) [5]
    proof
      let M be (A)multiset;
      assume !(x:A).
                 (multiplicity:(A)multiset->A->num) (M:(A)multiset)
                 (x:A) =
                 0 [6];
      (M:(A)multiset) = (mempty:(A)multiset) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [MEXTENSION; MEMPTY]),4,3,6;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBGOAL_THEN (parse_term "M:(A)multiset = mempty")
  (fun th -> ASM_REWRITE_TAC [th])),4,3,6,7;
    !(M:(A)multiset).
        {(a:A) | ~((multiplicity:(A)multiset->A->num) (M:(A)multiset)
                   (a:A) =
                   0)} SUBSET
        {}
        ==> (P:(A)multiset->bool) (M:(A)multiset) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM; NOT_IN_EMPTY]),4,3,5;
    (((!) :(A->bool)->bool)
     (\(a :A).
      (((!) :((A->bool)->bool)->bool)
       (\(s :A->bool).
        ((((==>) :bool->bool->bool)
          (((!) :((A)multiset->bool)->bool)
           (\(M :(A)multiset).
            ((((==>) :bool->bool->bool)
              ((((SUBSET) :(A->bool)->(A->bool)->bool)
                ((GSPEC :(A->bool)->A->bool)
                 (\(v :A).
                  (((?) :(A->bool)->bool)
                   (\(a :A).
                    ((((SETSPEC :A->bool->A->bool) (v :A))
                      (((~) :bool->bool)
                       ((((=) :num->num->bool)
                         (((multiplicity :(A)multiset->A->num)
                           (M :(A)multiset)) (a :A)))
                        ((NUMERAL :num->num) (_0 :num))))) (a :A)))))))
               (s :A->bool)))
             ((P :(A)multiset->bool) (M :(A)multiset))))))
         (((!) :((A)multiset->bool)->bool)
          (\(M :(A)multiset).
           ((((==>) :bool->bool->bool)
             ((((SUBSET) :(A->bool)->(A->bool)->bool)
               ((GSPEC :(A->bool)->A->bool)
                (\(v :A).
                 (((?) :(A->bool)->bool)
                  (\(a :A).
                   ((((SETSPEC :A->bool->A->bool) (v :A))
                     (((~) :bool->bool)
                      ((((=) :num->num->bool)
                        (((multiplicity :(A)multiset->A->num)
                          (M :(A)multiset)) (a :A)))
                       ((NUMERAL :num->num) (_0 :num))))) (a :A)))))))
              ((((INSERT) :A->(A->bool)->A->bool) (a :A)) (s :A->bool))))
            ((P :(A)multiset->bool) (M :(A)multiset)))))))))) [9]
    proof
      let a be A;
      (((!) :((A->bool)->bool)->bool)
       (\(s :A->bool).
        (((!) :((A)multiset->bool)->bool)
         (\(M :(A)multiset).
          ((((==>) :bool->bool->bool)
            ((((SUBSET) :(A->bool)->(A->bool)->bool)
              ((GSPEC :(A->bool)->A->bool)
               (\(v :A).
                (((?) :(A->bool)->bool)
                 (\(a :A).
                  ((((SETSPEC :A->bool->A->bool) (v :A))
                    (((~) :bool->bool)
                     ((((=) :num->num->bool)
                       (((multiplicity :(A)multiset->A->num)
                         (M :(A)multiset)) (a :A)))
                      ((NUMERAL :num->num) (_0 :num))))) (a :A)))))))
             ((((INSERT) :A->(A->bool)->A->bool) (a :A)) (s :A->bool))))
           ((((==>) :bool->bool->bool)
             (((!) :((A)multiset->bool)->bool)
              (\(M :(A)multiset).
               ((((==>) :bool->bool->bool)
                 ((((SUBSET) :(A->bool)->(A->bool)->bool)
                   ((GSPEC :(A->bool)->A->bool)
                    (\(v :A).
                     (((?) :(A->bool)->bool)
                      (\(a :A).
                       ((((SETSPEC :A->bool->A->bool) (v :A))
                         (((~) :bool->bool)
                          ((((=) :num->num->bool)
                            (((multiplicity :(A)multiset->A->num)
                              (M :(A)multiset)) (a :A)))
                           ((NUMERAL :num->num) (_0 :num))))) (a :A)))))))
                  (s :A->bool)))
                ((P :(A)multiset->bool) (M :(A)multiset))))))
            ((P :(A)multiset->bool) (M :(A)multiset)))))))) [10]
      proof
        let s be A->bool;
        let M be (A)multiset;
        assume {(a:A) | ~((multiplicity:(A)multiset->A->num)
                          (M:(A)multiset)
                          (a:A) =
                          0)} SUBSET
               (a:A) INSERT (s:A->bool) [11];
        assume !(M:(A)multiset).
                   {(a:A) | ~((multiplicity:(A)multiset->A->num)
                              (M:(A)multiset)
                              (a:A) =
                              0)} SUBSET
                   (s:A->bool)
                   ==> (P:(A)multiset->bool) (M:(A)multiset) [12];
        ?(n:num).
            (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a:A) =
            (n:num) /\
            {(a:A) | ~((multiplicity:(A)multiset->A->num)
                       (M:(A)multiset)
                       (a:A) =
                       0)} SUBSET
            (a:A) INSERT (s:A->bool) [13]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [GSYM EXISTS_REFL]),4,3,12,11;
        (!(n:num) (M:(A)multiset).
             (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a:A) =
             (n:num) /\
             {(a:A) | ~((multiplicity:(A)multiset->A->num)
                        (M:(A)multiset)
                        (a:A) =
                        0)} SUBSET
             (a:A) INSERT (s:A->bool)
             ==> (P:(A)multiset->bool) (M:(A)multiset))
        ==> (P:(A)multiset->bool) (M:(A)multiset) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN MATCH_MP_TAC),4,3,12,11,13;
        ((((==>) :bool->bool->bool)
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              (((!) :((A)multiset->bool)->bool)
               (\(M :(A)multiset).
                ((((==>) :bool->bool->bool)
                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                    ((GSPEC :(A->bool)->A->bool)
                     (\(v :A).
                      (((?) :(A->bool)->bool)
                       (\(a :A).
                        ((((SETSPEC :A->bool->A->bool) (v :A))
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             (((multiplicity :(A)multiset->A->num)
                               (M :(A)multiset)) (a :A)))
                            ((NUMERAL :num->num) (_0 :num))))) (a :A)))))))
                   (s :A->bool)))
                 ((P :(A)multiset->bool) (M :(A)multiset))))))
             (((!) :(A->bool)->bool)
              (\(a :A).
               (((!) :((A)multiset->bool)->bool)
                (\(M :(A)multiset).
                 ((((==>) :bool->bool->bool)
                   ((P :(A)multiset->bool) (M :(A)multiset)))
                  ((P :(A)multiset->bool)
                   ((((munion) :(A)multiset->(A)multiset->(A)multiset)
                     (M :(A)multiset))
                    ((msing :A->(A)multiset) (a :A)))))))))))
           (((!) :(num->bool)->bool)
            (\(n :num).
             (((!) :((A)multiset->bool)->bool)
              (\(M :(A)multiset).
               ((((==>) :bool->bool->bool)
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     (((multiplicity :(A)multiset->A->num)
                       (M :(A)multiset)) (a :A))) (n :num)))
                  ((((SUBSET) :(A->bool)->(A->bool)->bool)
                    ((GSPEC :(A->bool)->A->bool)
                     (\(v :A).
                      (((?) :(A->bool)->bool)
                       (\(a :A).
                        ((((SETSPEC :A->bool->A->bool) (v :A))
                          (((~) :bool->bool)
                           ((((=) :num->num->bool)
                             (((multiplicity :(A)multiset->A->num)
                               (M :(A)multiset)) (a :A)))
                            ((NUMERAL :num->num) (_0 :num))))) (a :A)))))))
                   ((((INSERT) :A->(A->bool)->A->bool) (a :A))
                    (s :A->bool)))))
                ((P :(A)multiset->bool) (M :(A)multiset)))))))))
         ((P :(A)multiset->bool) (M :(A)multiset))) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,12,11,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MP_TAC MULTISET_INDUCT_LEMMA1),4,3,12,11,15;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (REPEAT STRIP_TAC),4,3,10;
    (((!) :(A->bool)->bool)
     (\(x :A).
      (((!) :((A->bool)->bool)->bool)
       (\(s :A->bool).
        ((((==>) :bool->bool->bool)
          (((!) :((A)multiset->bool)->bool)
           (\(M :(A)multiset).
            ((((==>) :bool->bool->bool)
              ((((SUBSET) :(A->bool)->(A->bool)->bool)
                ((GSPEC :(A->bool)->A->bool)
                 (\(v :A).
                  (((?) :(A->bool)->bool)
                   (\(a :A).
                    ((((SETSPEC :A->bool->A->bool) (v :A))
                      (((~) :bool->bool)
                       ((((=) :num->num->bool)
                         (((multiplicity :(A)multiset->A->num)
                           (M :(A)multiset)) (a :A)))
                        ((NUMERAL :num->num) (_0 :num))))) (a :A)))))))
               (s :A->bool)))
             ((P :(A)multiset->bool) (M :(A)multiset))))))
         (((!) :((A)multiset->bool)->bool)
          (\(M :(A)multiset).
           ((((==>) :bool->bool->bool)
             ((((SUBSET) :(A->bool)->(A->bool)->bool)
               ((GSPEC :(A->bool)->A->bool)
                (\(v :A).
                 (((?) :(A->bool)->bool)
                  (\(a :A).
                   ((((SETSPEC :A->bool->A->bool) (v :A))
                     (((~) :bool->bool)
                      ((((=) :num->num->bool)
                        (((multiplicity :(A)multiset->A->num)
                          (M :(A)multiset)) (a :A)))
                       ((NUMERAL :num->num) (_0 :num))))) (a :A)))))))
              ((((INSERT) :A->(A->bool)->A->bool) (x :A)) (s :A->bool))))
            ((P :(A)multiset->bool) (M :(A)multiset)))))))))) [16]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (X_GEN_TAC (parse_term "a:A")),4,3,9;
    ((((/\) :bool->bool->bool)
      (((!) :((A)multiset->bool)->bool)
       (\(M :(A)multiset).
        ((((==>) :bool->bool->bool)
          ((((SUBSET) :(A->bool)->(A->bool)->bool)
            ((GSPEC :(A->bool)->A->bool)
             (\(v :A).
              (((?) :(A->bool)->bool)
               (\(a :A).
                ((((SETSPEC :A->bool->A->bool) (v :A))
                  (((~) :bool->bool)
                   ((((=) :num->num->bool)
                     (((multiplicity :(A)multiset->A->num)
                       (M :(A)multiset)) (a :A)))
                    ((NUMERAL :num->num) (_0 :num))))) (a :A)))))))
           (EMPTY :A->bool)))
         ((P :(A)multiset->bool) (M :(A)multiset))))))
     (((!) :(A->bool)->bool)
      (\(x :A).
       (((!) :((A->bool)->bool)->bool)
        (\(s :A->bool).
         ((((==>) :bool->bool->bool)
           (((!) :((A)multiset->bool)->bool)
            (\(M :(A)multiset).
             ((((==>) :bool->bool->bool)
               ((((SUBSET) :(A->bool)->(A->bool)->bool)
                 ((GSPEC :(A->bool)->A->bool)
                  (\(v :A).
                   (((?) :(A->bool)->bool)
                    (\(a :A).
                     ((((SETSPEC :A->bool->A->bool) (v :A))
                       (((~) :bool->bool)
                        ((((=) :num->num->bool)
                          (((multiplicity :(A)multiset->A->num)
                            (M :(A)multiset)) (a :A)))
                         ((NUMERAL :num->num) (_0 :num))))) (a :A)))))))
                (s :A->bool)))
              ((P :(A)multiset->bool) (M :(A)multiset))))))
          (((!) :((A)multiset->bool)->bool)
           (\(M :(A)multiset).
            ((((==>) :bool->bool->bool)
              ((((SUBSET) :(A->bool)->(A->bool)->bool)
                ((GSPEC :(A->bool)->A->bool)
                 (\(v :A).
                  (((?) :(A->bool)->bool)
                   (\(a :A).
                    ((((SETSPEC :A->bool->A->bool) (v :A))
                      (((~) :bool->bool)
                       ((((=) :num->num->bool)
                         (((multiplicity :(A)multiset->A->num)
                           (M :(A)multiset)) (a :A)))
                        ((NUMERAL :num->num) (_0 :num))))) (a :A)))))))
               ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                (s :A->bool))))
             ((P :(A)multiset->bool) (M :(A)multiset))))))))))) [17]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),4,3,8,16;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC FINITE_INDUCT),4,3,17;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let MULTISET_INDUCT = Miz3_inline.prove
 (`P mempty /\
   (!a:A M. P M ==> P (M munion (msing a)))
   ==> !M. P M`,
  ("@binding:Examples/multiwf.ml:179:4:MULTISET_INDUCT:0", {miz|parameter P be (A)multiset->bool;
(P:(A)multiset->bool) (mempty:(A)multiset) /\
(!(a:A) (M:(A)multiset).
     (P:(A)multiset->bool) (M:(A)multiset)
     ==> (P:(A)multiset->bool)
         ((M:(A)multiset) munion (msing:A->(A)multiset) (a:A)))
==> (!(M:(A)multiset). (P:(A)multiset->bool) (M:(A)multiset)) [1]
proof
  !(M:(A)multiset).
      (!(s:A->bool) (M:(A)multiset).
           (FINITE:(A->bool)->bool) (s:A->bool) /\
           {(a:A) | ~((multiplicity:(A)multiset->A->num)
                      (M:(A)multiset)
                      (a:A) =
                      0)} SUBSET
           (s:A->bool)
           ==> (P:(A)multiset->bool) (M:(A)multiset))
      ==> (P:(A)multiset->bool) (M:(A)multiset) [2]
  proof
    let M be (A)multiset;
    (multiplicity:(A)multiset->A->num)
    ((multiset:(A->num)->(A)multiset)
    ((multiplicity:(A)multiset->A->num) (M:(A)multiset))) =
    (multiplicity:(A)multiset->A->num) (M:(A)multiset) [3]
      by REWRITE_TAC [multiset_tybij];
    (multiplicity:(A)multiset->A->num)
    ((multiset:(A->num)->(A)multiset)
    (\(a:A). (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a:A))) =
    (\(a:A). (multiplicity:(A)multiset->A->num) (M:(A)multiset) (a:A)) [4]
      by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC (ONCE_DEPTH_CONV ETA_CONV)),3;
    ((((/\) :bool->bool->bool)
    ((FINITE :(A->bool)->bool)
     ((GSPEC :(A->bool)->A->bool)
      (\(v :A).
       (((?) :(A->bool)->bool)
        (\(a :A).
         ((((SETSPEC :A->bool->A->bool) (v :A))
           (((~) :bool->bool)
            ((((=) :num->num->bool)
              (((multiplicity :(A)multiset->A->num) (M :(A)multiset))
               (a :A))) ((NUMERAL :num->num) (_0 :num))))) (a :A))))))))
    ((((SUBSET) :(A->bool)->(A->bool)->bool)
     ((GSPEC :(A->bool)->A->bool)
      (\(v :A).
       (((?) :(A->bool)->bool)
        (\(a :A).
         ((((SETSPEC :A->bool->A->bool) (v :A))
           (((~) :bool->bool)
            ((((=) :num->num->bool)
              (((multiplicity :(A)multiset->A->num) (M :(A)multiset))
               (a :A))) ((NUMERAL :num->num) (_0 :num))))) (a :A)))))))
    ((GSPEC :(A->bool)->A->bool)
     (\(v :A).
      (((?) :(A->bool)->bool)
       (\(a :A).
        ((((SETSPEC :A->bool->A->bool) (v :A))
          (((~) :bool->bool)
           ((((=) :num->num->bool)
             (((multiplicity :(A)multiset->A->num) (M :(A)multiset))
              (a :A))) ((NUMERAL :num->num) (_0 :num))))) (a :A)))))))) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBSET_REFL; multiset_tybij]),4;
    ?(s:A->bool).
        (FINITE:(A->bool)->bool) (s:A->bool) /\
        {(a:A) | ~((multiplicity:(A)multiset->A->num) (M:(A)multiset)
                   (a:A) =
                   0)} SUBSET
        (s:A->bool) [6]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "{a:A | ~(multiplicity M a = 0)}")),5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN MATCH_MP_TAC),6;
  !(M:(A)multiset).
      (!(s:A->bool) (M:(A)multiset).
           (FINITE:(A->bool)->bool) (s:A->bool)
           ==> {(a:A) | ~((multiplicity:(A)multiset->A->num)
                          (M:(A)multiset)
                          (a:A) =
                          0)} SUBSET
               (s:A->bool)
           ==> (P:(A)multiset->bool) (M:(A)multiset))
      ==> (P:(A)multiset->bool) (M:(A)multiset) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_IMP]),2;
  (!(s:A->bool).
       (FINITE:(A->bool)->bool) (s:A->bool)
       ==> (!(M:(A)multiset).
                {(a:A) | ~((multiplicity:(A)multiset->A->num)
                           (M:(A)multiset)
                           (a:A) =
                           0)} SUBSET
                (s:A->bool)
                ==> (P:(A)multiset->bool) (M:(A)multiset)))
  ==> (!(M:(A)multiset). (P:(A)multiset->bool) (M:(A)multiset)) [8]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_IMP_FORALL_THM]),7;
qed
  by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) MP_TAC (MATCH_MP MULTISET_INDUCT_LEMMA2))),8;
|miz}));;

(* ========================================================================= *)
(* Part 2: Transcription of Tobias's paper.                                  *)
(* ========================================================================= *)

parse_as_infix("<<",(12,"right"));;

(* ------------------------------------------------------------------------- *)
(* Wellfounded part of a relation.                                           *)
(* ------------------------------------------------------------------------- *)

let WFP_RULES,WFP_INDUCT,WFP_CASES = new_inductive_definition
  `!x. (!y. y << x ==> WFP(<<) y) ==> WFP(<<) x`;;

(* ------------------------------------------------------------------------- *)
(* Wellfounded part induction.                                               *)
(* ------------------------------------------------------------------------- *)

let WFP_PART_INDUCT = Miz3_inline.prove
 (`!P. (!x. x IN WFP(<<) /\ (!y. y << x ==> P(y)) ==> P(x))
       ==> !x:A. x IN WFP(<<) ==> P(x)`,
  ("@binding:Examples/multiwf.ml:208:4:WFP_PART_INDUCT:0", {miz|parameter << be A->A->bool;
!(P:A->bool).
    (!(x:A).
         (x:A) IN (WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) /\
         (!(y:A). (y:A) << (x:A) ==> (P:A->bool) (y:A))
         ==> (P:A->bool) (x:A))
    ==> (!(x:A).
             (x:A) IN (WFP:(A->A->bool)->A->bool) ((<<):A->A->bool)
             ==> (P:A->bool) (x:A)) [1]
proof
  let P be A->bool;
  (!(x:A).
       (WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) (x:A) /\
       (!(y:A). (y:A) << (x:A) ==> (P:A->bool) (y:A))
       ==> (P:A->bool) (x:A))
  ==> (!(x:A).
           (WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) (x:A)
           ==> (P:A->bool) (x:A)) [2]
  proof
    assume !(x:A).
               (WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) (x:A) /\
               (!(y:A). (y:A) << (x:A) ==> (P:A->bool) (y:A))
               ==> (P:A->bool) (x:A) [3];
    !(x:A).
        (!(y:A).
             (y:A) << (x:A)
             ==> (WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) (y:A) /\
                 (P:A->bool) (y:A))
        ==> (WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) (x:A) /\
            (P:A->bool) (x:A) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [WFP_RULES]),3;
    !(x:A).
        (WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) (x:A)
        ==> (WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) (x:A) /\
            (P:A->bool) (x:A) [5]
      by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC WFP_INDUCT),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "a ==> b <=> a ==> a /\\ b")]),3,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN]),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A relation is wellfounded iff WFP is the whole universe.                  *)
(* ------------------------------------------------------------------------- *)

let WFP_WF = Miz3_inline.prove
 (`WF(<<) <=> (WFP(<<) = UNIV:A->bool)`,
  ("@binding:Examples/multiwf.ml:219:4:WFP_WF:0", {miz|parameter << be A->A->bool;
(WF:(A->A->bool)->bool) ((<<):A->A->bool) =
(WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) =
(:A) [1]
proof
  (!(P:A->bool).
       (!(x:A).
            (!(y:A). (y:A) << (x:A) ==> (P:A->bool) (y:A))
            ==> (P:A->bool) (x:A))
       ==> (!(x:A). (P:A->bool) (x:A)))
  ==> (!(x:A). (WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) (x:A)) [2]
    by MESON_TAC [WFP_RULES];
  (WF:(A->A->bool)->bool) ((<<):A->A->bool)
  ==> (WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) = (:A) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WF_IND; EXTENSION; IN; UNIV]),2;
  (WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) = (:A)
  ==> (WF:(A->A->bool)->bool) ((<<):A->A->bool) [4]
  proof
    assume (WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) = (:A) [5];
    (!(P:A->bool).
         (!(x:A).
              (x:A) IN (WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) /\
              (!(y:A). (y:A) << (x:A) ==> (P:A->bool) (y:A))
              ==> (P:A->bool) (x:A))
         ==> (!(x:A).
                  (x:A) IN
                  (WFP:(A->A->bool)->A->bool) ((<<):A->A->bool)
                  ==> (P:A->bool) (x:A)))
    ==> (WF:(A->A->bool)->bool) ((<<):A->A->bool) [6]
      by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [IN; UNIV; WF_IND]),5;
  qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC WFP_PART_INDUCT),5,6;
qed by MIZ3_HOL_BRANCHES [] 2 (EQ_TAC),3,4;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* This isn't needed for the result as such, but formalizes the last         *)
(* remarks in section 3 that the WFP is exactly those elements that cannot   *)
(* start infinite descending chains.                                         *)
(* ------------------------------------------------------------------------- *)

let WFP_DCHAIN = Miz3_inline.prove
 (`!(<<):A->A->bool.
        WFP(<<) = {a | !x. (!n. x(SUC n) << x n) ==> ~(x 0 = a)}`,
  ("@binding:Examples/multiwf.ml:232:4:WFP_DCHAIN:0", {miz|!(v:A->A->bool).
    (WFP:(A->A->bool)->A->bool) (v:A->A->bool) =
    {(a:A) | !(x:num->A).
                 (!(n:num).
                      (v:A->A->bool)
                      ((x:num->A) ((SUC:num->num) (n:num)))
                      ((x:num->A) (n:num)))
                 ==> ~((x:num->A) 0 = (a:A))} [1]
proof
  let << be A->A->bool;
  !(a:A).
      (!(y:A).
           (y:A) << (a:A)
           ==> (!(x:num->A).
                    (!(n:num).
                         (x:num->A) ((SUC:num->num) (n:num)) <<
                         (x:num->A) (n:num))
                    ==> ~((x:num->A) 0 = (y:A))))
      ==> (!(x:num->A).
               (!(n:num).
                    (x:num->A) ((SUC:num->num) (n:num)) <<
                    (x:num->A) (n:num))
               ==> ~((x:num->A) 0 = (a:A))) [2]
  proof
    let a be A;
    (!(y:A).
         (y:A) << (a:A)
         ==> (!(x:num->A).
                  (!(n:num).
                       (x:num->A) ((SUC:num->num) (n:num)) <<
                       (x:num->A) (n:num))
                  ==> ~((x:num->A) 0 = (y:A))))
    ==> (!(x:num->A).
             (!(n:num).
                  (x:num->A) ((SUC:num->num) (n:num)) <<
                  (x:num->A) (n:num))
             ==> ~((x:num->A) 0 = (a:A))) [3]
    proof
      assume !(y:A).
                 (y:A) << (a:A)
                 ==> (!(x:num->A).
                          (!(n:num).
                               (x:num->A) ((SUC:num->num) (n:num)) <<
                               (x:num->A) (n:num))
                          ==> ~((x:num->A) 0 = (y:A))) [4];
      !(x:num->A).
          (!(n:num).
               (x:num->A) ((SUC:num->num) (n:num)) <<
               (x:num->A) (n:num))
          ==> ~((x:num->A) 0 = (a:A)) [5]
      proof
        let x be num->A;
        (!(n:num).
             (x:num->A) ((SUC:num->num) (n:num)) << (x:num->A) (n:num))
        ==> ~((x:num->A) 0 = (a:A)) [6]
        proof
          assume !(n:num).
                     (x:num->A) ((SUC:num->num) (n:num)) <<
                     (x:num->A) (n:num) [7];
          (x:num->A) 0 = (a:A) ==> (F:bool) [8]
          proof
            assume (x:num->A) 0 = (a:A) [9];
            (x:num->A) ((SUC:num->num) 0) << (a:A) [10]
              by MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC []),7,9;
            ((!(n:num).
                  ((x:num->A) o (SUC:num->num))
                  ((SUC:num->num) (n:num)) <<
                  ((x:num->A) o (SUC:num->num)) (n:num))
             ==> ~(((x:num->A) o (SUC:num->num)) 0 =
                   (x:num->A) ((SUC:num->num) 0)))
            ==> (F:bool) [11]
              by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [o_THM]),7,9;
            ~(!(x':num->A).
                  (!(n:num).
                       (x':num->A) ((SUC:num->num) (n:num)) <<
                       (x':num->A) (n:num))
                  ==> ~((x':num->A) 0 = (x:num->A) ((SUC:num->num) 0))) [12]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "(x:num->A) o SUC")))),7,9,11;
            (x:num->A) ((SUC:num->num) 0) << (a:A) /\
            ~(!(x':num->A).
                  (!(n:num).
                       (x':num->A) ((SUC:num->num) (n:num)) <<
                       (x':num->A) (n:num))
                  ==> ~((x':num->A) 0 = (x:num->A) ((SUC:num->num) 0))) [13]
              by MIZ3_HOL_BRANCHES [""; ""] 2 (CONJ_TAC),7,9,10,12;
            ((x:num->A) ((SUC:num->num) 0) << (a:A)
             ==> (!(x':num->A).
                      (!(n:num).
                           (x':num->A) ((SUC:num->num) (n:num)) <<
                           (x':num->A) (n:num))
                      ==> ~((x':num->A) 0 =
                            (x:num->A) ((SUC:num->num) 0))))
            ==> (F:bool) [14]
              by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [NOT_IMP]),7,9,13;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_X_ASSUM ((o) MP_TAC (SPEC (parse_term "(x:num->A) (SUC 0)")))),4,7,9,14;
        qed by MIZ3_HOL_BRANCHES [""; ""] 1 (DISCH_TAC),4,7,8;
      qed by MIZ3_HOL_BRANCHES [""] 1 (DISCH_TAC),4,6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (X_GEN_TAC (parse_term "x:num->A")),4,5;
  qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),3;
  !(x:A).
      (!(y:A).
           (y:A) << (x:A)
           ==> (!(x:num->A).
                    (!(n:num).
                         (x:num->A) ((SUC:num->num) (n:num)) <<
                         (x:num->A) (n:num))
                    ==> ~((x:num->A) 0 = (y:A))))
      ==> (!(x':num->A).
               (!(n:num).
                    (x':num->A) ((SUC:num->num) (n:num)) <<
                    (x':num->A) (n:num))
               ==> ~((x':num->A) 0 = (x:A))) [15]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "a:A")),2;
  !(x:A).
      (WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) (x:A)
      ==> (!(x':num->A).
               (!(n:num).
                    (x':num->A) ((SUC:num->num) (n:num)) <<
                    (x':num->A) (n:num))
               ==> ~((x':num->A) 0 = (x:A))) [16]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC WFP_INDUCT),15;
  !(a:A).
      (!(x:num->A).
           (!(n:num).
                (x:num->A) ((SUC:num->num) (n:num)) <<
                (x:num->A) (n:num))
           ==> ~((x:num->A) 0 = (a:A)))
      ==> (WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) (a:A) [17]
  proof
    let a be A;
    ~(WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) (a:A)
    ==> ~(!(x:num->A).
              (!(n:num).
                   (x:num->A) ((SUC:num->num) (n:num)) <<
                   (x:num->A) (n:num))
              ==> ~((x:num->A) 0 = (a:A))) [18]
    proof
      assume ~(WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) (a:A) [19];
      !(x:A).
          ~(WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) (x:A)
          ==> (?(y:A).
                   ~(WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) (y:A) /\
                   (y:A) << (x:A)) [20]
      proof
        let x be A;
        ~(!(y:A).
              (y:A) << (x:A)
              ==> (WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) (y:A))
        ==> (?(y:A).
                 ~(WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) (y:A) /\
                 (y:A) << (x:A)) [21]
          by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),19;
      qed
        by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC ((o) LAND_CONV RAND_CONV) [WFP_CASES]),19,21;
      (?(f:num->A).
           (f:num->A) 0 = (a:A) /\
           (!(n:num).
                ~(WFP:(A->A->bool)->A->bool) ((<<):A->A->bool)
                 ((f:num->A) (n:num))) /\
           (!(n:num).
                (f:num->A) ((SUC:num->num) (n:num)) <<
                (f:num->A) (n:num)))
      ==> ~(!(x:num->A).
                (!(n:num).
                     (x:num->A) ((SUC:num->num) (n:num)) <<
                     (x:num->A) (n:num))
                ==> ~((x:num->A) 0 = (a:A))) [22]
        by MIZ3_HOL_CONTEXT [""] (MESON_TAC []),19;
      ((!(x:A).
            ~(WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) (x:A)
            ==> (?(y:A).
                     ~(WFP:(A->A->bool)->A->bool) ((<<):A->A->bool)
                      (y:A) /\
                     (y:A) << (x:A)))
       ==> (?(f:num->A).
                (f:num->A) 0 = (a:A) /\
                (!(n:num).
                     ~(WFP:(A->A->bool)->A->bool) ((<<):A->A->bool)
                      ((f:num->A) (n:num))) /\
                (!(n:num).
                     (f:num->A) ((SUC:num->num) (n:num)) <<
                     (f:num->A) (n:num))))
      ==> ~(!(x:num->A).
                (!(n:num).
                     (x:num->A) ((SUC:num->num) (n:num)) <<
                     (x:num->A) (n:num))
                ==> ~((x:num->A) 0 = (a:A))) [23]
        by MIZ3_HOL_BRANCHES [""] 2 (ANTS_TAC),19,20,22;
      ((\(n:num) (x:A).
            ~(WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) (x:A))
       0
       (a:A) /\
       (!(n:num) (x:A).
            (\(n:num) (x:A).
                 ~(WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) (x:A))
            (n:num)
            (x:A)
            ==> (?(y:A).
                     (\(n:num) (x:A).
                          ~(WFP:(A->A->bool)->A->bool)
                           ((<<):A->A->bool)
                           (x:A))
                     ((SUC:num->num) (n:num))
                     (y:A) /\
                     (\(n:num) (x:A) (y:A). (y:A) << (x:A)) (n:num)
                     (x:A)
                     (y:A)))
       ==> (?(f:num->A).
                (f:num->A) 0 = (a:A) /\
                (!(n:num).
                     (\(n:num) (x:A).
                          ~(WFP:(A->A->bool)->A->bool)
                           ((<<):A->A->bool)
                           (x:A))
                     (n:num)
                     ((f:num->A) (n:num))) /\
                (!(n:num).
                     (\(n:num) (x:A) (y:A). (y:A) << (x:A)) (n:num)
                     ((f:num->A) (n:num))
                     ((f:num->A) ((SUC:num->num) (n:num))))))
      ==> ~(!(x:num->A).
                (!(n:num).
                     (x:num->A) ((SUC:num->num) (n:num)) <<
                     (x:num->A) (n:num))
                ==> ~((x:num->A) 0 = (a:A))) [24]
        by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),19,23;
    qed by MIZ3_HOL_BRANCHES [""] 1 (MP_TAC
  (ISPECL
     [parse_term "\\(n:num) (x:A). ~WFP(<<) x";
     parse_term "\\(n:num) x y. ((<<):A->A->bool) y x";
     parse_term "a:A"] DEPENDENT_CHOICE_FIXED)),19,24;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM]),18;
  !(x:A).
      (!(x':num->A).
           (!(n:num).
                (x':num->A) ((SUC:num->num) (n:num)) <<
                (x':num->A) (n:num))
           ==> ~((x':num->A) 0 = (x:A)))
      ==> (WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) (x:A) [25]
    by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "a:A")),17;
  (!(x:A).
       (WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) (x:A)
       ==> (!(x':num->A).
                (!(n:num).
                     (x':num->A) ((SUC:num->num) (n:num)) <<
                     (x':num->A) (n:num))
                ==> ~((x':num->A) 0 = (x:A)))) /\
  (!(x:A).
       (!(x':num->A).
            (!(n:num).
                 (x':num->A) ((SUC:num->num) (n:num)) <<
                 (x':num->A) (n:num))
            ==> ~((x':num->A) 0 = (x:A)))
       ==> (WFP:(A->A->bool)->A->bool) ((<<):A->A->bool) (x:A)) [26]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),16,25;
  (!(x:A).
       (x:A) IN (WFP:(A->A->bool)->A->bool) ((<<):A->A->bool)
       ==> (!(x':num->A).
                (!(n:num).
                     (x':num->A) ((SUC:num->num) (n:num)) <<
                     (x':num->A) (n:num))
                ==> ~((x':num->A) 0 = (x:A)))) /\
  (!(x:A).
       (!(x':num->A).
            (!(n:num).
                 (x':num->A) ((SUC:num->num) (n:num)) <<
                 (x':num->A) (n:num))
            ==> ~((x':num->A) 0 = (x:A)))
       ==> (x:A) IN (WFP:(A->A->bool)->A->bool) ((<<):A->A->bool)) [27]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN]),26;
  ((((/\) :bool->bool->bool)
    ((((SUBSET) :(A->bool)->(A->bool)->bool)
      ((WFP :(A->A->bool)->A->bool) ((<<) :A->A->bool)))
     ((GSPEC :(A->bool)->A->bool)
      (\(v :A).
       (((?) :(A->bool)->bool)
        (\(a :A).
         ((((SETSPEC :A->bool->A->bool) (v :A))
           (((!) :((num->A)->bool)->bool)
            (\(x :num->A).
             ((((==>) :bool->bool->bool)
               (((!) :(num->bool)->bool)
                (\(n :num).
                 ((((<<) :A->A->bool)
                   ((x :num->A) ((SUC :num->num) (n :num))))
                  ((x :num->A) (n :num))))))
              (((~) :bool->bool)
               ((((=) :A->A->bool)
                 ((x :num->A) ((NUMERAL :num->num) (_0 :num)))) (a :A)))))))
          (a :A))))))))
   ((((SUBSET) :(A->bool)->(A->bool)->bool)
     ((GSPEC :(A->bool)->A->bool)
      (\(v :A).
       (((?) :(A->bool)->bool)
        (\(a :A).
         ((((SETSPEC :A->bool->A->bool) (v :A))
           (((!) :((num->A)->bool)->bool)
            (\(x :num->A).
             ((((==>) :bool->bool->bool)
               (((!) :(num->bool)->bool)
                (\(n :num).
                 ((((<<) :A->A->bool)
                   ((x :num->A) ((SUC :num->num) (n :num))))
                  ((x :num->A) (n :num))))))
              (((~) :bool->bool)
               ((((=) :A->A->bool)
                 ((x :num->A) ((NUMERAL :num->num) (_0 :num)))) (a :A)))))))
          (a :A)))))))
    ((WFP :(A->A->bool)->A->bool) ((<<) :A->A->bool)))) [28]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SUBSET; IN_ELIM_THM]),27;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC SUBSET_ANTISYM),28;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The multiset order.                                                       *)
(* ------------------------------------------------------------------------- *)

let morder = new_definition
  `morder(<<) N M <=> ?M0 a K. (M = M0 munion (msing a)) /\
                               (N = M0 munion K) /\
                               (!b. b mmember K ==> b << a)`;;

(* ------------------------------------------------------------------------- *)
(* We separate off this part from the proof of LEMMA_2_1.                    *)
(* ------------------------------------------------------------------------- *)

let LEMMA_2_0 = Miz3_inline.prove
 (`morder(<<) N (M0 munion (msing a))
   ==> (?M. morder(<<) M M0 /\ (N = M munion (msing a))) \/
       (?K. (N = M0 munion K) /\ (!b:A. b mmember K ==> b << a))`,
  ("@binding:Examples/multiwf.ml:264:4:LEMMA_2_0:0", {miz|parameter N M0 be (A)multiset;
parameter << be A->A->bool;
parameter a be A;
(morder:(A->A->bool)->(A)multiset->(A)multiset->bool) ((<<):A->A->bool)
(N:(A)multiset)
((M0:(A)multiset) munion (msing:A->(A)multiset) (a:A))
==> (?(M:(A)multiset).
         (morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
         ((<<):A->A->bool)
         (M:(A)multiset)
         (M0:(A)multiset) /\
         (N:(A)multiset) =
         (M:(A)multiset) munion (msing:A->(A)multiset) (a:A)) \/
    (?(K:(A)multiset).
         (N:(A)multiset) = (M0:(A)multiset) munion (K:(A)multiset) /\
         (!(b:A). (b:A) mmember (K:(A)multiset) ==> (b:A) << (a:A))) [1]
proof
  !(K:(A)multiset) (M1:(A)multiset) (b:A).
      (!(b':A). (b':A) mmember (K:(A)multiset) ==> (b':A) << (b:A))
      ==> (N:(A)multiset) = (M1:(A)multiset) munion (K:(A)multiset)
      ==> (M0:(A)multiset) munion (msing:A->(A)multiset) (a:A) =
          (M1:(A)multiset) munion (msing:A->(A)multiset) (b:A)
      ==> (?(M:(A)multiset).
               (morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
               ((<<):A->A->bool)
               (M:(A)multiset)
               (M0:(A)multiset) /\
               (N:(A)multiset) =
               (M:(A)multiset) munion (msing:A->(A)multiset) (a:A)) \/
          (?(K:(A)multiset).
               (N:(A)multiset) =
               (M0:(A)multiset) munion (K:(A)multiset) /\
               (!(b:A).
                    (b:A) mmember (K:(A)multiset) ==> (b:A) << (a:A))) [2]
  proof
    let K M1 be (A)multiset;
    let b be A;
    assume !(b':A). (b':A) mmember (K:(A)multiset) ==> (b':A) << (b:A) [3];
    assume (N:(A)multiset) = (M1:(A)multiset) munion (K:(A)multiset) [4];
    assume (M0:(A)multiset) munion (msing:A->(A)multiset) (a:A) =
           (M1:(A)multiset) munion (msing:A->(A)multiset) (b:A) [5];
    (b:A) = (a:A)
    ==> (?(M:(A)multiset).
             (morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
             ((<<):A->A->bool)
             (M:(A)multiset)
             (M0:(A)multiset) /\
             (N:(A)multiset) =
             (M:(A)multiset) munion (msing:A->(A)multiset) (a:A)) \/
        (?(K:(A)multiset).
             (N:(A)multiset) = (M0:(A)multiset) munion (K:(A)multiset) /\
             (!(b:A). (b:A) mmember (K:(A)multiset) ==> (b:A) << (a:A))) [6]
    proof
      assume (b:A) = (a:A) [7];
      (!(b':A). (b':A) mmember (K:(A)multiset) ==> (b':A) << (a:A))
      ==> (N:(A)multiset) = (M1:(A)multiset) munion (K:(A)multiset)
      ==> (M0:(A)multiset) munion (msing:A->(A)multiset) (a:A) =
          (M1:(A)multiset) munion (msing:A->(A)multiset) (a:A)
      ==> (?(K:(A)multiset).
               (N:(A)multiset) =
               (M0:(A)multiset) munion (K:(A)multiset) /\
               (!(b:A).
                    (b:A) mmember (K:(A)multiset) ==> (b:A) << (a:A))) [8]
      proof
        assume !(b':A).
                   (b':A) mmember (K:(A)multiset) ==> (b':A) << (a:A) [9];
        assume (N:(A)multiset) =
               (M1:(A)multiset) munion (K:(A)multiset) [10];
        assume (M0:(A)multiset) munion (msing:A->(A)multiset) (a:A) =
               (M1:(A)multiset) munion (msing:A->(A)multiset) (a:A) [11];
        (N:(A)multiset) = (M0:(A)multiset) munion (K:(A)multiset) /\
        (!(b:A). (b:A) mmember (K:(A)multiset) ==> (b:A) << (a:A)) [12]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [MUNION_11]),11,10,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "K:(A)multiset")),11,10,9,12;
      ?(K:(A)multiset).
          (N:(A)multiset) = (M0:(A)multiset) munion (K:(A)multiset) /\
          (!(b:A). (b:A) mmember (K:(A)multiset) ==> (b:A) << (a:A)) [13]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_THEN (parse_term "b:A = a") SUBST_ALL_TAC),5,4,3,7,8;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISJ2_TAC),5,4,3,7,13;
    ~((b:A) = (a:A))
    ==> (?(M:(A)multiset).
             (morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
             ((<<):A->A->bool)
             (M:(A)multiset)
             (M0:(A)multiset) /\
             (N:(A)multiset) =
             (M:(A)multiset) munion (msing:A->(A)multiset) (a:A)) \/
        (?(K:(A)multiset).
             (N:(A)multiset) = (M0:(A)multiset) munion (K:(A)multiset) /\
             (!(b:A). (b:A) mmember (K:(A)multiset) ==> (b:A) << (a:A))) [14]
    proof
      assume ~((b:A) = (a:A)) [15];
      (multiplicity:(A)multiset->A->num) (M0:(A)multiset) (a:A) + 1 =
      (multiplicity:(A)multiset->A->num) (M1:(A)multiset) (a:A) + 0
      ==> ~((multiplicity:(A)multiset->A->num) (M1:(A)multiset) (a:A) +
            0 =
            0) [16] by MIZ3_HOL_CONTEXT [""; ""; ""] (ARITH_TAC),4,3,15;
      (multiplicity:(A)multiset->A->num) (M0:(A)multiset) (a:A) +
      (if (a:A) = (a:A) then 1 else 0) =
      (multiplicity:(A)multiset->A->num) (M1:(A)multiset) (a:A) +
      (if (a:A) = (b:A) then 1 else 0)
      ==> ~((multiplicity:(A)multiset->A->num) (M1:(A)multiset) (a:A) +
            0 =
            0) [17]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),4,3,15,16;
      (!(a':A).
           (multiplicity:(A)multiset->A->num) (M0:(A)multiset) (a':A) +
           (if (a':A) = (a:A) then 1 else 0) =
           (multiplicity:(A)multiset->A->num) (M1:(A)multiset) (a':A) +
           (if (a':A) = (b:A) then 1 else 0))
      ==> ~((multiplicity:(A)multiset->A->num) (M1:(A)multiset) (a:A) +
            0 =
            0) [18]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "a:A")))),4,3,15,17;
      (M0:(A)multiset) munion (msing:A->(A)multiset) (a:A) =
      (M1:(A)multiset) munion (msing:A->(A)multiset) (b:A)
      ==> (a:A) mmember
          (M1:(A)multiset) munion (msing:A->(A)multiset) (b:A) /\
          ~((b:A) = (a:A)) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [MEXTENSION; MUNION; MSING; mmember]),4,3,15,18;
      (a:A) mmember
      (M1:(A)multiset) munion (msing:A->(A)multiset) (b:A) /\
      ~((b:A) = (a:A)) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "M0 munion (msing a) = M1 munion (msing(b:A))")),5,4,3,15,19;
      (M1:(A)multiset) =
      (M1:(A)multiset) mdiff (msing:A->(A)multiset) (a:A) munion
      (msing:A->(A)multiset) (a:A) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MAP_EVERY MATCH_MP_TAC [MMEMBER_MDIFF; MUNION_INUNION]),5,4,3,15,20;
      ?(M2:(A)multiset).
          (M1:(A)multiset) =
          (M2:(A)multiset) munion (msing:A->(A)multiset) (a:A) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "M1 mdiff (msing(a:A))")),5,4,3,15,21;
      !(M2:(A)multiset).
          (M1:(A)multiset) =
          (M2:(A)multiset) munion (msing:A->(A)multiset) (a:A)
          ==> (?(M:(A)multiset).
                   (morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
                   ((<<):A->A->bool)
                   (M:(A)multiset)
                   (M0:(A)multiset) /\
                   (N:(A)multiset) =
                   (M:(A)multiset) munion (msing:A->(A)multiset) (a:A)) [23]
      proof
        let M2 be (A)multiset;
        assume (M1:(A)multiset) =
               (M2:(A)multiset) munion (msing:A->(A)multiset) (a:A) [24];
        (M0:(A)multiset) munion (msing:A->(A)multiset) (a:A) =
        (M2:(A)multiset) munion
        (msing:A->(A)multiset) (a:A) munion
        (msing:A->(A)multiset) (b:A)
        ==> (M0:(A)multiset) =
            (M2:(A)multiset) munion (msing:A->(A)multiset) (b:A) [25]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (MESON_TAC [MUNION_AC; MUNION_11]),4,3,15,24;
        (M0:(A)multiset) munion (msing:A->(A)multiset) (a:A) =
        (M1:(A)multiset) munion (msing:A->(A)multiset) (b:A)
        ==> (M0:(A)multiset) =
            (M2:(A)multiset) munion (msing:A->(A)multiset) (b:A) /\
            (K:(A)multiset) munion (M2:(A)multiset) =
            (M2:(A)multiset) munion (K:(A)multiset) /\
            (!(b':A).
                 (b':A) mmember (K:(A)multiset) ==> (b':A) << (b:A)) [26]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MUNION_AC]),4,3,15,24,25;
        (M0:(A)multiset) =
        (M2:(A)multiset) munion (msing:A->(A)multiset) (b:A) /\
        (K:(A)multiset) munion (M2:(A)multiset) =
        (M2:(A)multiset) munion (K:(A)multiset) /\
        (!(b':A). (b':A) mmember (K:(A)multiset) ==> (b':A) << (b:A)) [27]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "M0 munion msing (a:A) = M1 munion msing b")),5,4,3,15,24,26;
        ?(M0':(A)multiset) (a:A) (K':(A)multiset).
            (M0:(A)multiset) =
            (M0':(A)multiset) munion (msing:A->(A)multiset) (a:A) /\
            (K:(A)multiset) munion (M2:(A)multiset) =
            (M0':(A)multiset) munion (K':(A)multiset) /\
            (!(b:A). (b:A) mmember (K':(A)multiset) ==> (b:A) << (a:A)) [28]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "M2:(A)multiset"; parse_term "b:A"; parse_term "K:(A)multiset"]),5,4,3,15,24,27;
        (morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
        ((<<):A->A->bool)
        ((K:(A)multiset) munion (M2:(A)multiset))
        (M0:(A)multiset) [29]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [morder]),5,4,3,15,24,28;
        (morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
        ((<<):A->A->bool)
        ((M2:(A)multiset) munion (K:(A)multiset))
        (M0:(A)multiset) /\
        (N:(A)multiset) =
        ((M2:(A)multiset) munion (K:(A)multiset)) munion
        (msing:A->(A)multiset) (a:A) [30]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MUNION_AC]),5,4,3,15,24,29;
        ?(M:(A)multiset).
            (morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
            ((<<):A->A->bool)
            (M:(A)multiset)
            (M0:(A)multiset) /\
            (N:(A)multiset) =
            (M:(A)multiset) munion (msing:A->(A)multiset) (a:A) [31]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "M2 munion K:(A)multiset")),5,4,3,15,24,30;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ALL_TAC),5,4,3,15,24,31;
      ?(M:(A)multiset).
          (morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
          ((<<):A->A->bool)
          (M:(A)multiset)
          (M0:(A)multiset) /\
          (N:(A)multiset) =
          (M:(A)multiset) munion (msing:A->(A)multiset) (a:A) [32]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN (parse_term "?M2. M1 = M2 munion (msing(a:A))") STRIP_ASSUME_TAC),5,4,3,15,22,23;
    qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISJ1_TAC),5,4,3,15,32;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (ASM_CASES_TAC (parse_term "b:A = a")),5,4,3,6,14;
  (?(M0':(A)multiset) (a':A) (K:(A)multiset).
       (M0:(A)multiset) munion (msing:A->(A)multiset) (a:A) =
       (M0':(A)multiset) munion (msing:A->(A)multiset) (a':A) /\
       (N:(A)multiset) = (M0':(A)multiset) munion (K:(A)multiset) /\
       (!(b:A). (b:A) mmember (K:(A)multiset) ==> (b:A) << (a':A)))
  ==> (?(M:(A)multiset).
           (morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
           ((<<):A->A->bool)
           (M:(A)multiset)
           (M0:(A)multiset) /\
           (N:(A)multiset) =
           (M:(A)multiset) munion (msing:A->(A)multiset) (a:A)) \/
      (?(K:(A)multiset).
           (N:(A)multiset) = (M0:(A)multiset) munion (K:(A)multiset) /\
           (!(b:A). (b:A) mmember (K:(A)multiset) ==> (b:A) << (a:A))) [33] by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  (EVERY_TCL
     (map X_CHOOSE_THEN
        [parse_term "M1:(A)multiset";
        parse_term "b:A";
        parse_term "K:(A)multiset"]) STRIP_ASSUME_TAC)),2;
qed by MIZ3_HOL_BRANCHES [] 1 (GEN_REWRITE_TAC LAND_CONV [morder]),33;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The sequence of lemmas from Tobias's paper.                               *)
(* ------------------------------------------------------------------------- *)

let LEMMA_2_1 = Miz3_inline.prove
 (`(!M b:A. b << a /\ M IN WFP(morder(<<))
            ==> (M munion (msing b)) IN WFP(morder(<<))) /\
   M0 IN WFP(morder(<<)) /\
   (!M. morder(<<) M M0 ==> (M munion (msing a)) IN WFP(morder(<<)))
   ==> (M0 munion (msing a)) IN WFP(morder(<<))`,
  ("@binding:Examples/multiwf.ml:291:4:LEMMA_2_1:0", {miz|parameter M0 be (A)multiset;
parameter a be A;
parameter << be A->A->bool;
(!(M:(A)multiset) (b:A).
     (b:A) << (a:A) /\
     (M:(A)multiset) IN
     (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
     ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
     ((<<):A->A->bool))
     ==> (M:(A)multiset) munion (msing:A->(A)multiset) (b:A) IN
         (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
         ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
         ((<<):A->A->bool))) /\
(M0:(A)multiset) IN
(WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
((<<):A->A->bool)) /\
(!(M:(A)multiset).
     (morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
     ((<<):A->A->bool)
     (M:(A)multiset)
     (M0:(A)multiset)
     ==> (M:(A)multiset) munion (msing:A->(A)multiset) (a:A) IN
         (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
         ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
         ((<<):A->A->bool)))
==> (M0:(A)multiset) munion (msing:A->(A)multiset) (a:A) IN
    (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
    ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
    ((<<):A->A->bool)) [1]
proof
  (!(M:(A)multiset).
       (morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
       ((<<):A->A->bool)
       (M:(A)multiset)
       (M0:(A)multiset)
       ==> (M:(A)multiset) munion (msing:A->(A)multiset) (a:A) IN
           (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
           ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
           ((<<):A->A->bool)))
  ==> (M0:(A)multiset) IN
      (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
      ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
      ((<<):A->A->bool))
  ==> (!(M:(A)multiset) (b:A).
           (b:A) << (a:A) /\
           (M:(A)multiset) IN
           (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
           ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
           ((<<):A->A->bool))
           ==> (M:(A)multiset) munion (msing:A->(A)multiset) (b:A) IN
               (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
               ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
               ((<<):A->A->bool)))
  ==> (M0:(A)multiset) munion (msing:A->(A)multiset) (a:A) IN
      (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
      ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
      ((<<):A->A->bool)) [2]
  proof
    assume !(M:(A)multiset).
               (morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
               ((<<):A->A->bool)
               (M:(A)multiset)
               (M0:(A)multiset)
               ==> (M:(A)multiset) munion (msing:A->(A)multiset) (a:A) IN
                   (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
                   ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
                   ((<<):A->A->bool)) [3];
    assume (M0:(A)multiset) IN
           (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
           ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
           ((<<):A->A->bool)) [4];
    assume !(M:(A)multiset) (b:A).
               (b:A) << (a:A) /\
               (M:(A)multiset) IN
               (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
               ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
               ((<<):A->A->bool))
               ==> (M:(A)multiset) munion (msing:A->(A)multiset) (b:A) IN
                   (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
                   ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
                   ((<<):A->A->bool)) [5];
    !(N:(A)multiset).
        (morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
        ((<<):A->A->bool)
        (N:(A)multiset)
        ((M0:(A)multiset) munion (msing:A->(A)multiset) (a:A))
        ==> (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
            ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
            ((<<):A->A->bool))
            (N:(A)multiset) [6]
    proof
      let N be (A)multiset;
      (?(M:(A)multiset).
           (morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
           ((<<):A->A->bool)
           (M:(A)multiset)
           (M0:(A)multiset) /\
           (N:(A)multiset) =
           (M:(A)multiset) munion (msing:A->(A)multiset) (a:A))
      ==> (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
          ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
          ((<<):A->A->bool))
          (N:(A)multiset) [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [IN]),5,4,3;
      !(N:(A)multiset).
          (!(b:A).
               (b:A) mmember (mempty:(A)multiset) ==> (b:A) << (a:A))
          ==> (N:(A)multiset) =
              (M0:(A)multiset) munion (mempty:(A)multiset)
          ==> (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
              ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
              ((<<):A->A->bool))
              (N:(A)multiset) [8]
      proof
        let N be (A)multiset;
        assume !(b:A).
                   (b:A) mmember (mempty:(A)multiset)
                   ==> (b:A) << (a:A) [9];
        assume (N:(A)multiset) =
               (M0:(A)multiset) munion (mempty:(A)multiset) [10];
        (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
        ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
        ((<<):A->A->bool))
        (N:(A)multiset) [11]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [IN; MUNION_EMPTY]),5,4,3,10,9;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [MUNION_ASSOC; MMEMBER_MUNION; MMEMBER_MSING])),5,4,3,10,9,11;
      !(a':A) (K:(A)multiset) (N:(A)multiset).
          (!(b:A).
               (b:A) mmember
               (K:(A)multiset) munion (msing:A->(A)multiset) (a':A)
               ==> (b:A) << (a:A))
          ==> (N:(A)multiset) =
              (M0:(A)multiset) munion
              (K:(A)multiset) munion
              (msing:A->(A)multiset) (a':A)
          ==> (!(N:(A)multiset).
                   (N:(A)multiset) =
                   (M0:(A)multiset) munion (K:(A)multiset) /\
                   (!(b:A).
                        (b:A) mmember (K:(A)multiset)
                        ==> (b:A) << (a:A))
                   ==> (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
                       ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
                       ((<<):A->A->bool))
                       (N:(A)multiset))
          ==> (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
              ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
              ((<<):A->A->bool))
              (N:(A)multiset) [12]
      proof
        let a' be A;
        let K N be (A)multiset;
        assume !(b:A).
                   (b:A) mmember
                   (K:(A)multiset) munion (msing:A->(A)multiset) (a':A)
                   ==> (b:A) << (a:A) [13];
        assume (N:(A)multiset) =
               (M0:(A)multiset) munion
               (K:(A)multiset) munion
               (msing:A->(A)multiset) (a':A) [14];
        assume !(N:(A)multiset).
                   (N:(A)multiset) =
                   (M0:(A)multiset) munion (K:(A)multiset) /\
                   (!(b:A).
                        (b:A) mmember (K:(A)multiset)
                        ==> (b:A) << (a:A))
                   ==> (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
                       ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
                       ((<<):A->A->bool))
                       (N:(A)multiset) [15];
        (!(b:A).
             (b:A) mmember (K:(A)multiset) \/ (b:A) = (a':A)
             ==> (b:A) << (a:A))
        ==> (N:(A)multiset) =
            ((M0:(A)multiset) munion (K:(A)multiset)) munion
            (msing:A->(A)multiset) (a':A)
        ==> (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
            ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
            ((<<):A->A->bool))
            (N:(A)multiset) [16]
        proof
          assume !(b:A).
                     (b:A) mmember (K:(A)multiset) \/ (b:A) = (a':A)
                     ==> (b:A) << (a:A) [17];
          assume (N:(A)multiset) =
                 ((M0:(A)multiset) munion (K:(A)multiset)) munion
                 (msing:A->(A)multiset) (a':A) [18];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN; MUNION_EMPTY]),5,4,3,15,18,17;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [MUNION_ASSOC; MMEMBER_MUNION; MMEMBER_MSING])),5,4,3,15,14,13,16;
      (!(N:(A)multiset).
           (N:(A)multiset) =
           (M0:(A)multiset) munion (mempty:(A)multiset) /\
           (!(b:A).
                (b:A) mmember (mempty:(A)multiset) ==> (b:A) << (a:A))
           ==> (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
               ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
               ((<<):A->A->bool))
               (N:(A)multiset)) /\
      (!(a':A) (K:(A)multiset).
           (!(N:(A)multiset).
                (N:(A)multiset) =
                (M0:(A)multiset) munion (K:(A)multiset) /\
                (!(b:A).
                     (b:A) mmember (K:(A)multiset) ==> (b:A) << (a:A))
                ==> (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
                    ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
                    ((<<):A->A->bool))
                    (N:(A)multiset))
           ==> (!(N:(A)multiset).
                    (N:(A)multiset) =
                    (M0:(A)multiset) munion
                    (K:(A)multiset) munion
                    (msing:A->(A)multiset) (a':A) /\
                    (!(b:A).
                         (b:A) mmember
                         (K:(A)multiset) munion
                         (msing:A->(A)multiset) (a':A)
                         ==> (b:A) << (a:A))
                    ==> (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
                        ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
                        ((<<):A->A->bool))
                        (N:(A)multiset))) [19]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (REPEAT STRIP_TAC),5,4,3,8,12;
      !(K:(A)multiset) (N:(A)multiset).
          (N:(A)multiset) = (M0:(A)multiset) munion (K:(A)multiset) /\
          (!(b:A). (b:A) mmember (K:(A)multiset) ==> (b:A) << (a:A))
          ==> (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
              ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
              ((<<):A->A->bool))
              (N:(A)multiset) [20]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC MULTISET_INDUCT),5,4,3,19;
      !(N:(A)multiset) (K:(A)multiset).
          (N:(A)multiset) = (M0:(A)multiset) munion (K:(A)multiset) /\
          (!(b:A). (b:A) mmember (K:(A)multiset) ==> (b:A) << (a:A))
          ==> (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
              ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
              ((<<):A->A->bool))
              (N:(A)multiset) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),5,4,3,20;
      !(K:(A)multiset).
          (N:(A)multiset) = (M0:(A)multiset) munion (K:(A)multiset) /\
          (!(b:A). (b:A) mmember (K:(A)multiset) ==> (b:A) << (a:A))
          ==> (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
              ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
              ((<<):A->A->bool))
              (N:(A)multiset) [22]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SPEC_TAC ((parse_term "N:(A)multiset"), (parse_term "N:(A)multiset"))),5,4,3,21;
      (?(K:(A)multiset).
           (N:(A)multiset) = (M0:(A)multiset) munion (K:(A)multiset) /\
           (!(b:A). (b:A) mmember (K:(A)multiset) ==> (b:A) << (a:A)))
      ==> (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
          ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
          ((<<):A->A->bool))
          (N:(A)multiset) [23]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),5,4,3,22;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 2 (DISCH_THEN ((o) (DISJ_CASES_THEN MP_TAC) (MATCH_MP LEMMA_2_0))),5,4,3,7,23;
    !(y:(A)multiset).
        (morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
        ((<<):A->A->bool)
        (y:(A)multiset)
        ((M0:(A)multiset) munion (msing:A->(A)multiset) (a:A))
        ==> (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
            ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
            ((<<):A->A->bool))
            (y:(A)multiset) [24]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (X_GEN_TAC (parse_term "N:(A)multiset")),5,4,3,6;
    (WFP:((A)multiset->(A)multiset->bool)->(A)multiset->bool)
    ((morder:(A->A->bool)->(A)multiset->(A)multiset->bool)
    ((<<):A->A->bool))
    ((M0:(A)multiset) munion (msing:A->(A)multiset) (a:A)) [25]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC WFP_RULES),5,4,3,24;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [IN]),5,4,3,25;
qed by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
|miz}));;

let LEMMA_2_2 = Miz3_inline.prove
 (`(!M b. b << a /\ M IN WFP(morder(<<))
          ==> (M munion (msing b)) IN WFP(morder(<<)))
   ==> !M. M IN WFP(morder(<<)) ==> (M munion (msing a)) IN WFP(morder(<<))`,
  ("@binding:Examples/multiwf.ml:307:4:LEMMA_2_2:0", {miz|parameter a be ?144242;
parameter << be ?144242->?144242->bool;
(!(M:(?144242)multiset) (b:?144242).
     (b:?144242) << (a:?144242) /\
     (M:(?144242)multiset) IN
     (WFP:((?144242)multiset->(?144242)multiset->bool)->(?144242)multiset->bool)
     ((morder:(?144242->?144242->bool)->(?144242)multiset->(?144242)multiset->bool)
     ((<<):?144242->?144242->bool))
     ==> (M:(?144242)multiset) munion
         (msing:?144242->(?144242)multiset) (b:?144242) IN
         (WFP:((?144242)multiset->(?144242)multiset->bool)->(?144242)multiset->bool)
         ((morder:(?144242->?144242->bool)->(?144242)multiset->(?144242)multiset->bool)
         ((<<):?144242->?144242->bool)))
==> (!(M:(?144242)multiset).
         (M:(?144242)multiset) IN
         (WFP:((?144242)multiset->(?144242)multiset->bool)->(?144242)multiset->bool)
         ((morder:(?144242->?144242->bool)->(?144242)multiset->(?144242)multiset->bool)
         ((<<):?144242->?144242->bool))
         ==> (M:(?144242)multiset) munion
             (msing:?144242->(?144242)multiset) (a:?144242) IN
             (WFP:((?144242)multiset->(?144242)multiset->bool)->(?144242)multiset->bool)
             ((morder:(?144242->?144242->bool)->(?144242)multiset->(?144242)multiset->bool)
             ((<<):?144242->?144242->bool))) [1]
proof
  assume !(M:(?144242)multiset) (b:?144242).
             (b:?144242) << (a:?144242) /\
             (M:(?144242)multiset) IN
             (WFP:((?144242)multiset->(?144242)multiset->bool)->(?144242)multiset->bool)
             ((morder:(?144242->?144242->bool)->(?144242)multiset->(?144242)multiset->bool)
             ((<<):?144242->?144242->bool))
             ==> (M:(?144242)multiset) munion
                 (msing:?144242->(?144242)multiset) (b:?144242) IN
                 (WFP:((?144242)multiset->(?144242)multiset->bool)->(?144242)multiset->bool)
                 ((morder:(?144242->?144242->bool)->(?144242)multiset->(?144242)multiset->bool)
                 ((<<):?144242->?144242->bool)) [2];
  !(M:(?144242)multiset).
      (!(y:(?144242)multiset).
           (morder:(?144242->?144242->bool)->(?144242)multiset->(?144242)multiset->bool)
           ((<<):?144242->?144242->bool)
           (y:(?144242)multiset)
           (M:(?144242)multiset)
           ==> (y:(?144242)multiset) munion
               (msing:?144242->(?144242)multiset) (a:?144242) IN
               (WFP:((?144242)multiset->(?144242)multiset->bool)->(?144242)multiset->bool)
               ((morder:(?144242->?144242->bool)->(?144242)multiset->(?144242)multiset->bool)
               ((<<):?144242->?144242->bool)))
      ==> (M:(?144242)multiset) IN
          (WFP:((?144242)multiset->(?144242)multiset->bool)->(?144242)multiset->bool)
          ((morder:(?144242->?144242->bool)->(?144242)multiset->(?144242)multiset->bool)
          ((<<):?144242->?144242->bool))
      ==> (M:(?144242)multiset) munion
          (msing:?144242->(?144242)multiset) (a:?144242) IN
          (WFP:((?144242)multiset->(?144242)multiset->bool)->(?144242)multiset->bool)
          ((morder:(?144242->?144242->bool)->(?144242)multiset->(?144242)multiset->bool)
          ((<<):?144242->?144242->bool)) [3]
  proof
    let M be (?144242)multiset;
    assume !(y:(?144242)multiset).
               (morder:(?144242->?144242->bool)->(?144242)multiset->(?144242)multiset->bool)
               ((<<):?144242->?144242->bool)
               (y:(?144242)multiset)
               (M:(?144242)multiset)
               ==> (y:(?144242)multiset) munion
                   (msing:?144242->(?144242)multiset) (a:?144242) IN
                   (WFP:((?144242)multiset->(?144242)multiset->bool)->(?144242)multiset->bool)
                   ((morder:(?144242->?144242->bool)->(?144242)multiset->(?144242)multiset->bool)
                   ((<<):?144242->?144242->bool)) [4];
    assume (M:(?144242)multiset) IN
           (WFP:((?144242)multiset->(?144242)multiset->bool)->(?144242)multiset->bool)
           ((morder:(?144242->?144242->bool)->(?144242)multiset->(?144242)multiset->bool)
           ((<<):?144242->?144242->bool)) [5];
    (!(M:(?144242)multiset) (b:?144242).
         (b:?144242) << (a:?144242) /\
         (M:(?144242)multiset) IN
         (WFP:((?144242)multiset->(?144242)multiset->bool)->(?144242)multiset->bool)
         ((morder:(?144242->?144242->bool)->(?144242)multiset->(?144242)multiset->bool)
         ((<<):?144242->?144242->bool))
         ==> (M:(?144242)multiset) munion
             (msing:?144242->(?144242)multiset) (b:?144242) IN
             (WFP:((?144242)multiset->(?144242)multiset->bool)->(?144242)multiset->bool)
             ((morder:(?144242->?144242->bool)->(?144242)multiset->(?144242)multiset->bool)
             ((<<):?144242->?144242->bool))) /\
    (M:(?144242)multiset) IN
    (WFP:((?144242)multiset->(?144242)multiset->bool)->(?144242)multiset->bool)
    ((morder:(?144242->?144242->bool)->(?144242)multiset->(?144242)multiset->bool)
    ((<<):?144242->?144242->bool)) /\
    (!(M':(?144242)multiset).
         (morder:(?144242->?144242->bool)->(?144242)multiset->(?144242)multiset->bool)
         ((<<):?144242->?144242->bool)
         (M':(?144242)multiset)
         (M:(?144242)multiset)
         ==> (M':(?144242)multiset) munion
             (msing:?144242->(?144242)multiset) (a:?144242) IN
             (WFP:((?144242)multiset->(?144242)multiset->bool)->(?144242)multiset->bool)
             ((morder:(?144242->?144242->bool)->(?144242)multiset->(?144242)multiset->bool)
             ((<<):?144242->?144242->bool))) [6]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),2,5,4;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC LEMMA_2_1),2,5,4,6;
  !(M:(?144242)multiset).
      (M:(?144242)multiset) IN
      (WFP:((?144242)multiset->(?144242)multiset->bool)->(?144242)multiset->bool)
      ((morder:(?144242->?144242->bool)->(?144242)multiset->(?144242)multiset->bool)
      ((<<):?144242->?144242->bool)) /\
      (!(y:(?144242)multiset).
           (morder:(?144242->?144242->bool)->(?144242)multiset->(?144242)multiset->bool)
           ((<<):?144242->?144242->bool)
           (y:(?144242)multiset)
           (M:(?144242)multiset)
           ==> (y:(?144242)multiset) munion
               (msing:?144242->(?144242)multiset) (a:?144242) IN
               (WFP:((?144242)multiset->(?144242)multiset->bool)->(?144242)multiset->bool)
               ((morder:(?144242->?144242->bool)->(?144242)multiset->(?144242)multiset->bool)
               ((<<):?144242->?144242->bool)))
      ==> (M:(?144242)multiset) munion
          (msing:?144242->(?144242)multiset) (a:?144242) IN
          (WFP:((?144242)multiset->(?144242)multiset->bool)->(?144242)multiset->bool)
          ((morder:(?144242->?144242->bool)->(?144242)multiset->(?144242)multiset->bool)
          ((<<):?144242->?144242->bool)) [7]
    by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),2,3;
qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC WFP_PART_INDUCT),2,7;
|miz}));;

let LEMMA_2_3 = Miz3_inline.prove
 (`WF(<<)
   ==> !a M. M IN WFP(morder(<<)) ==> (M munion (msing a)) IN WFP(morder(<<))`,
  ("@binding:Examples/multiwf.ml:314:4:LEMMA_2_3:0", {miz|parameter << be ?144276->?144276->bool;
(WF:(?144276->?144276->bool)->bool) ((<<):?144276->?144276->bool)
==> (!(a:?144276) (M:(?144276)multiset).
         (M:(?144276)multiset) IN
         (WFP:((?144276)multiset->(?144276)multiset->bool)->(?144276)multiset->bool)
         ((morder:(?144276->?144276->bool)->(?144276)multiset->(?144276)multiset->bool)
         ((<<):?144276->?144276->bool))
         ==> (M:(?144276)multiset) munion
             (msing:?144276->(?144276)multiset) (a:?144276) IN
             (WFP:((?144276)multiset->(?144276)multiset->bool)->(?144276)multiset->bool)
             ((morder:(?144276->?144276->bool)->(?144276)multiset->(?144276)multiset->bool)
             ((<<):?144276->?144276->bool))) [1]
proof
  !(a:?144276).
      (!(y:?144276).
           (y:?144276) << (a:?144276)
           ==> (!(M:(?144276)multiset).
                    (M:(?144276)multiset) IN
                    (WFP:((?144276)multiset->(?144276)multiset->bool)->(?144276)multiset->bool)
                    ((morder:(?144276->?144276->bool)->(?144276)multiset->(?144276)multiset->bool)
                    ((<<):?144276->?144276->bool))
                    ==> (M:(?144276)multiset) munion
                        (msing:?144276->(?144276)multiset) (y:?144276) IN
                        (WFP:((?144276)multiset->(?144276)multiset->bool)->(?144276)multiset->bool)
                        ((morder:(?144276->?144276->bool)->(?144276)multiset->(?144276)multiset->bool)
                        ((<<):?144276->?144276->bool))))
      ==> (!(M:(?144276)multiset).
               (M:(?144276)multiset) IN
               (WFP:((?144276)multiset->(?144276)multiset->bool)->(?144276)multiset->bool)
               ((morder:(?144276->?144276->bool)->(?144276)multiset->(?144276)multiset->bool)
               ((<<):?144276->?144276->bool))
               ==> (M:(?144276)multiset) munion
                   (msing:?144276->(?144276)multiset) (a:?144276) IN
                   (WFP:((?144276)multiset->(?144276)multiset->bool)->(?144276)multiset->bool)
                   ((morder:(?144276->?144276->bool)->(?144276)multiset->(?144276)multiset->bool)
                   ((<<):?144276->?144276->bool))) [2]
    by MESON_TAC [LEMMA_2_2];
  (!(P:?144276->bool).
       (!(x:?144276).
            (!(y:?144276).
                 (y:?144276) << (x:?144276)
                 ==> (P:?144276->bool) (y:?144276))
            ==> (P:?144276->bool) (x:?144276))
       ==> (!(x:?144276). (P:?144276->bool) (x:?144276)))
  ==> (!(a:?144276) (M:(?144276)multiset).
           (M:(?144276)multiset) IN
           (WFP:((?144276)multiset->(?144276)multiset->bool)->(?144276)multiset->bool)
           ((morder:(?144276->?144276->bool)->(?144276)multiset->(?144276)multiset->bool)
           ((<<):?144276->?144276->bool))
           ==> (M:(?144276)multiset) munion
               (msing:?144276->(?144276)multiset) (a:?144276) IN
               (WFP:((?144276)multiset->(?144276)multiset->bool)->(?144276)multiset->bool)
               ((morder:(?144276->?144276->bool)->(?144276)multiset->(?144276)multiset->bool)
               ((<<):?144276->?144276->bool))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN MATCH_MP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [WF_IND]),3;
|miz}));;

let LEMMA_2_4 = Miz3_inline.prove
 (`WF(<<) ==> !M. M IN WFP(morder(<<))`,
  ("@binding:Examples/multiwf.ml:319:4:LEMMA_2_4:0", {miz|parameter << be ?144281->?144281->bool;
(WF:(?144281->?144281->bool)->bool) ((<<):?144281->?144281->bool)
==> (!(M:(?144281)multiset).
         (M:(?144281)multiset) IN
         (WFP:((?144281)multiset->(?144281)multiset->bool)->(?144281)multiset->bool)
         ((morder:(?144281->?144281->bool)->(?144281)multiset->(?144281)multiset->bool)
         ((<<):?144281->?144281->bool))) [1]
proof
  assume (WF:(?144281->?144281->bool)->bool)
         ((<<):?144281->?144281->bool) [2];
  !(y:(?144281)multiset).
      (morder:(?144281->?144281->bool)->(?144281)multiset->(?144281)multiset->bool)
      ((<<):?144281->?144281->bool)
      (y:(?144281)multiset)
      (mempty:(?144281)multiset)
      ==> (WFP:((?144281)multiset->(?144281)multiset->bool)->(?144281)multiset->bool)
          ((morder:(?144281->?144281->bool)->(?144281)multiset->(?144281)multiset->bool)
          ((<<):?144281->?144281->bool))
          (y:(?144281)multiset) [3]
    by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [morder; MUNION_MEMPTY]),2;
  (WFP:((?144281)multiset->(?144281)multiset->bool)->(?144281)multiset->bool)
  ((morder:(?144281->?144281->bool)->(?144281)multiset->(?144281)multiset->bool)
  ((<<):?144281->?144281->bool))
  (mempty:(?144281)multiset) [4]
    by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC WFP_RULES),2,3;
  (mempty:(?144281)multiset) IN
  (WFP:((?144281)multiset->(?144281)multiset->bool)->(?144281)multiset->bool)
  ((morder:(?144281->?144281->bool)->(?144281)multiset->(?144281)multiset->bool)
  ((<<):?144281->?144281->bool)) [5]
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [IN]),2,4;
  !(a:?144281) (M:(?144281)multiset).
      (M:(?144281)multiset) IN
      (WFP:((?144281)multiset->(?144281)multiset->bool)->(?144281)multiset->bool)
      ((morder:(?144281->?144281->bool)->(?144281)multiset->(?144281)multiset->bool)
      ((<<):?144281->?144281->bool))
      ==> (M:(?144281)multiset) munion
          (msing:?144281->(?144281)multiset) (a:?144281) IN
          (WFP:((?144281)multiset->(?144281)multiset->bool)->(?144281)multiset->bool)
          ((morder:(?144281->?144281->bool)->(?144281)multiset->(?144281)multiset->bool)
          ((<<):?144281->?144281->bool)) [6]
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [LEMMA_2_3]),2;
  (mempty:(?144281)multiset) IN
  (WFP:((?144281)multiset->(?144281)multiset->bool)->(?144281)multiset->bool)
  ((morder:(?144281->?144281->bool)->(?144281)multiset->(?144281)multiset->bool)
  ((<<):?144281->?144281->bool)) /\
  (!(a:?144281) (M:(?144281)multiset).
       (M:(?144281)multiset) IN
       (WFP:((?144281)multiset->(?144281)multiset->bool)->(?144281)multiset->bool)
       ((morder:(?144281->?144281->bool)->(?144281)multiset->(?144281)multiset->bool)
       ((<<):?144281->?144281->bool))
       ==> (M:(?144281)multiset) munion
           (msing:?144281->(?144281)multiset) (a:?144281) IN
           (WFP:((?144281)multiset->(?144281)multiset->bool)->(?144281)multiset->bool)
           ((morder:(?144281->?144281->bool)->(?144281)multiset->(?144281)multiset->bool)
           ((<<):?144281->?144281->bool))) [7]
    by MIZ3_HOL_BRANCHES [""] 2 (CONJ_TAC),2,5,6;
qed by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC MULTISET_INDUCT),2,7;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Hence the final result.                                                   *)
(* ------------------------------------------------------------------------- *)

let MORDER_WF = Miz3_inline.prove
 (`WF(<<) ==> WF(morder(<<))`,
  ("@binding:Examples/multiwf.ml:330:4:MORDER_WF:0", {miz|parameter << be ?144297->?144297->bool;
(WF:(?144297->?144297->bool)->bool) ((<<):?144297->?144297->bool)
==> (WF:((?144297)multiset->(?144297)multiset->bool)->bool)
    ((morder:(?144297->?144297->bool)->(?144297)multiset->(?144297)multiset->bool)
    ((<<):?144297->?144297->bool)) [1] by SIMP_TAC [WFP_WF; EXTENSION; IN_UNIV; LEMMA_2_4];
|miz}));;

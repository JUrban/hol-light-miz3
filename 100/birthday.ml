(* ========================================================================= *)
(* Birthday problem.                                                         *)
(* ========================================================================= *)

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Restricted function space.                                                *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("-->",(13,"right"));;

let funspace = new_definition
 `(s --> t) = {f:A->B | (!x. x IN s ==> f(x) IN t) /\
                        (!x. ~(x IN s) ==> f(x) = @y. T)}`;;

(* ------------------------------------------------------------------------- *)
(* Sizes.                                                                    *)
(* ------------------------------------------------------------------------- *)

let FUNSPACE_EMPTY = Miz3_inline.prove
 (`({} --> t) = {(\x. @y. T)}`,
  ("@binding:100/birthday.ml:21:4:FUNSPACE_EMPTY:0", {miz|parameter t be ?143000->bool;
{} --> (t:?143000->bool) = {(\(x:?142996). @(y:?143000). (T:bool))} [1]
proof
  !(x:?142996->?143000).
      (!(x':?142996).
           (x:?142996->?143000) (x':?142996) = (@(y:?143000). (T:bool))) =
      (x:?142996->?143000) =
      (\(x:?142996). @(y:?143000). (T:bool)) [2]
    by REWRITE_TAC [FUN_EQ_THM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; IN_SING; funspace; IN_ELIM_THM; NOT_IN_EMPTY]),2;
|miz}));;

let HAS_SIZE_FUNSPACE = Miz3_inline.prove
 (`!s:A->bool t:B->bool m n.
        s HAS_SIZE m /\ t HAS_SIZE n ==> (s --> t) HAS_SIZE (n EXP m)`,
  ("@binding:100/birthday.ml:26:4:HAS_SIZE_FUNSPACE:0", {miz|!(s:A->bool) (t:B->bool) (m:num) (n:num).
    (s:A->bool) HAS_SIZE (m:num) /\ (t:B->bool) HAS_SIZE (n:num)
    ==> (s:A->bool) --> (t:B->bool) HAS_SIZE (n:num) EXP (m:num) [1]
proof
  !(t:B->bool) (n:num) (m:num).
      0 = (m:num) /\
      (FINITE:(B->bool)->bool) (t:B->bool) /\
      (CARD:(B->bool)->num) (t:B->bool) = (n:num)
      ==> (SUC:num->num) (m:num) = (n:num) EXP (m:num) [2]
  proof
    let t be B->bool;
    let n m be num;
    (n:num) = (CARD:(B->bool)->num) (t:B->bool)
    ==> (FINITE:(B->bool)->bool) (t:B->bool)
    ==> (m:num) = 0
    ==> (SUC:num->num) (m:num) = (n:num) EXP (m:num) [3]
    proof
      assume (n:num) = (CARD:(B->bool)->num) (t:B->bool) [4];
      assume (FINITE:(B->bool)->bool) (t:B->bool) [5];
      assume (m:num) = 0 [6];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [EXP; ARITH]),6,5,4;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) STRIP_ASSUME_TAC GSYM)),3;
  !(t:B->bool) (m:num) (n:num).
      0 = (m:num) /\
      (FINITE:(B->bool)->bool) (t:B->bool) /\
      (CARD:(B->bool)->num) (t:B->bool) = (n:num)
      ==> (SUC:num->num) (m:num) = (n:num) EXP (m:num) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  !(t:B->bool) (m:num) (n:num).
      (CARD:(A->bool)->num) {} = (m:num) /\
      (FINITE:(B->bool)->bool) (t:B->bool) /\
      (CARD:(B->bool)->num) (t:B->bool) = (n:num)
      ==> (FINITE:((A->B)->bool)->bool) ({} --> (t:B->bool)) /\
          (CARD:((A->B)->bool)->num) ({} --> (t:B->bool)) =
          (n:num) EXP (m:num) [8]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [CARD_CLAUSES; FINITE_RULES; FUNSPACE_EMPTY; NOT_IN_EMPTY]),7;
  !(x:A) (s:A->bool) (t:B->bool) (n:num) (m:num).
      (t:B->bool) HAS_SIZE (n:num)
      ==> (CARD:(A->bool)->num) ((x:A) INSERT (s:A->bool)) = (m:num)
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> ~((x:A) IN (s:A->bool))
      ==> (!(t:B->bool) (m:num) (n:num).
               (CARD:(A->bool)->num) (s:A->bool) = (m:num) /\
               (t:B->bool) HAS_SIZE (n:num)
               ==> (s:A->bool) --> (t:B->bool) HAS_SIZE
                   (n:num) EXP (m:num))
      ==> (x:A) INSERT (s:A->bool) --> (t:B->bool) HAS_SIZE
          (n:num) EXP (m:num) [9]
  proof
    let x be A;
    let s be A->bool;
    let t be B->bool;
    let n m be num;
    assume (t:B->bool) HAS_SIZE (n:num) [10];
    assume (CARD:(A->bool)->num) ((x:A) INSERT (s:A->bool)) = (m:num) [11];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [12];
    assume ~((x:A) IN (s:A->bool)) [13];
    assume !(t:B->bool) (m:num) (n:num).
               (CARD:(A->bool)->num) (s:A->bool) = (m:num) /\
               (t:B->bool) HAS_SIZE (n:num)
               ==> (s:A->bool) --> (t:B->bool) HAS_SIZE
                   (n:num) EXP (m:num) [14];
    !(f:A->B).
        ((!(x':A).
              (x':A) IN (x:A) INSERT (s:A->bool)
              ==> (f:A->B) (x':A) IN (t:B->bool)) /\
         (!(x':A).
              ~((x':A) IN (x:A) INSERT (s:A->bool))
              ==> (f:A->B) (x':A) = (@(y:B). (T:bool)))) =
        (?(p1:B) (p2:A->B).
             (f:A->B) =
             (\(u:A).
                  if (u:A) = (x:A) then (p1:B) else (p2:A->B) (u:A)) /\
             (p1:B) IN (t:B->bool) /\
             (!(x:A).
                  (x:A) IN (s:A->bool)
                  ==> (p2:A->B) (x:A) IN (t:B->bool)) /\
             (!(x:A).
                  ~((x:A) IN (s:A->bool))
                  ==> (p2:A->B) (x:A) = (@(y:B). (T:bool)))) [15]
    proof
      let f be A->B;
      (!(x':A).
           ~((x':A) IN (x:A) INSERT (s:A->bool))
           ==> (f:A->B) (x':A) = (@(y:B). (T:bool)))
      ==> (!(x':A).
               (x':A) IN (x:A) INSERT (s:A->bool)
               ==> (f:A->B) (x':A) IN (t:B->bool))
      ==> (?(p1:B) (p2:A->B).
               (f:A->B) =
               (\(u:A).
                    if (u:A) = (x:A) then (p1:B) else (p2:A->B) (u:A)) /\
               (p1:B) IN (t:B->bool) /\
               (!(x:A).
                    (x:A) IN (s:A->bool)
                    ==> (p2:A->B) (x:A) IN (t:B->bool)) /\
               (!(x:A).
                    ~((x:A) IN (s:A->bool))
                    ==> (p2:A->B) (x:A) = (@(y:B). (T:bool)))) [16]
      proof
        assume !(x':A).
                   ~((x':A) IN (x:A) INSERT (s:A->bool))
                   ==> (f:A->B) (x':A) = (@(y:B). (T:bool)) [17];
        assume !(x':A).
                   (x':A) IN (x:A) INSERT (s:A->bool)
                   ==> (f:A->B) (x':A) IN (t:B->bool) [18];
        (!(x':A).
             (f:A->B) (x':A) =
             (if (x':A) = (x:A)
              then (f:A->B) (x:A)
              else if (x':A) = (x:A)
                   then @(y:B). (T:bool)
                   else (f:A->B) (x':A))) /\
        (f:A->B) (x:A) IN (t:B->bool) /\
        (!(x':A).
             (x':A) IN (s:A->bool)
             ==> (if (x':A) = (x:A)
                  then @(y:B). (T:bool)
                  else (f:A->B) (x':A)) IN
                 (t:B->bool)) /\
        (!(x':A).
             ~((x':A) IN (s:A->bool))
             ==> (if (x':A) = (x:A)
                  then @(y:B). (T:bool)
                  else (f:A->B) (x':A)) =
                 (@(y:B). (T:bool))) [19]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_INSERT]),14,13,12,11,10,18,17;
        (f:A->B) =
        (\(u:A).
             if (u:A) = (x:A)
             then (f:A->B) (x:A)
             else (\(u:A).
                       if (u:A) = (x:A)
                       then @(y:B). (T:bool)
                       else (f:A->B) (u:A))
                  (u:A)) /\
        (f:A->B) (x:A) IN (t:B->bool) /\
        (!(x':A).
             (x':A) IN (s:A->bool)
             ==> (\(u:A).
                      if (u:A) = (x:A)
                      then @(y:B). (T:bool)
                      else (f:A->B) (u:A))
                 (x':A) IN
                 (t:B->bool)) /\
        (!(x':A).
             ~((x':A) IN (s:A->bool))
             ==> (\(u:A).
                      if (u:A) = (x:A)
                      then @(y:B). (T:bool)
                      else (f:A->B) (u:A))
                 (x':A) =
                 (@(y:B). (T:bool))) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),14,13,12,11,10,18,17,19;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "(f:A->B) x";
  parse_term "\\u. if u = x then @y. T else (f:A->B) u"]),14,13,12,11,10,18,17,20;
      (!(x':A).
           (x':A) IN (x:A) INSERT (s:A->bool)
           ==> (f:A->B) (x':A) IN (t:B->bool)) /\
      (!(x':A).
           ~((x':A) IN (x:A) INSERT (s:A->bool))
           ==> (f:A->B) (x':A) = (@(y:B). (T:bool)))
      ==> (?(p1:B) (p2:A->B).
               (f:A->B) =
               (\(u:A).
                    if (u:A) = (x:A) then (p1:B) else (p2:A->B) (u:A)) /\
               (p1:B) IN (t:B->bool) /\
               (!(x:A).
                    (x:A) IN (s:A->bool)
                    ==> (p2:A->B) (x:A) IN (t:B->bool)) /\
               (!(x:A).
                    ~((x:A) IN (s:A->bool))
                    ==> (p2:A->B) (x:A) = (@(y:B). (T:bool)))) [21]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),14,13,12,11,10,16;
      !(y:B) (g:A->B).
          (f:A->B) =
          (\(u:A). if (u:A) = (x:A) then (y:B) else (g:A->B) (u:A)) /\
          (y:B) IN (t:B->bool) /\
          (!(x:A).
               (x:A) IN (s:A->bool) ==> (g:A->B) (x:A) IN (t:B->bool)) /\
          (!(x:A).
               ~((x:A) IN (s:A->bool))
               ==> (g:A->B) (x:A) = (@(y:B). (T:bool)))
          ==> (!(x':A).
                   (x':A) IN (x:A) INSERT (s:A->bool)
                   ==> (f:A->B) (x':A) IN (t:B->bool)) /\
              (!(x':A).
                   ~((x':A) IN (x:A) INSERT (s:A->bool))
                   ==> (f:A->B) (x':A) = (@(y:B). (T:bool))) [22]
      proof
        let y be B;
        let g be A->B;
        (!(x:A).
             ~((x:A) IN (s:A->bool))
             ==> (g:A->B) (x:A) = (@(y:B). (T:bool)))
        ==> (!(x:A).
                 (x:A) IN (s:A->bool) ==> (g:A->B) (x:A) IN (t:B->bool))
        ==> (y:B) IN (t:B->bool)
        ==> (f:A->B) =
            (\(u:A). if (u:A) = (x:A) then (y:B) else (g:A->B) (u:A))
        ==> (!(x':A).
                 (x':A) IN (x:A) INSERT (s:A->bool)
                 ==> (f:A->B) (x':A) IN (t:B->bool)) /\
            (!(x':A).
                 ~((x':A) IN (x:A) INSERT (s:A->bool))
                 ==> (f:A->B) (x':A) = (@(y:B). (T:bool))) [23]
        proof
          assume !(x:A).
                     ~((x:A) IN (s:A->bool))
                     ==> (g:A->B) (x:A) = (@(y:B). (T:bool)) [24];
          assume !(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (g:A->B) (x:A) IN (t:B->bool) [25];
          assume (y:B) IN (t:B->bool) [26];
          assume (f:A->B) =
                 (\(u:A).
                      if (u:A) = (x:A) then (y:B) else (g:A->B) (u:A)) [27];
          (!(x':A).
               (x':A) IN (x:A) INSERT (s:A->bool)
               ==> (\(u:A).
                        if (u:A) = (x:A) then (y:B) else (g:A->B) (u:A))
                   (x':A) IN
                   (t:B->bool)) /\
          (!(x':A).
               ~((x':A) IN (x:A) INSERT (s:A->bool))
               ==> (\(u:A).
                        if (u:A) = (x:A) then (y:B) else (g:A->B) (u:A))
                   (x':A) =
                   (@(y:B). (T:bool))) [28]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_INSERT]),14,13,12,11,10,26,25,24;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),14,13,12,11,10,27,26,25,24,28;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),14,13,12,11,10,23;
      !(p1:B) (p2:A->B).
          (f:A->B) =
          (\(u:A). if (u:A) = (x:A) then (p1:B) else (p2:A->B) (u:A)) /\
          (p1:B) IN (t:B->bool) /\
          (!(x:A).
               (x:A) IN (s:A->bool) ==> (p2:A->B) (x:A) IN (t:B->bool)) /\
          (!(x:A).
               ~((x:A) IN (s:A->bool))
               ==> (p2:A->B) (x:A) = (@(y:B). (T:bool)))
          ==> (!(x':A).
                   (x':A) IN (x:A) INSERT (s:A->bool)
                   ==> (f:A->B) (x':A) IN (t:B->bool)) /\
              (!(x':A).
                   ~((x':A) IN (x:A) INSERT (s:A->bool))
                   ==> (f:A->B) (x':A) = (@(y:B). (T:bool))) [29]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "y:B"; parse_term "g:A->B"]),14,13,12,11,10,22;
      (?(p1:B) (p2:A->B).
           (f:A->B) =
           (\(u:A). if (u:A) = (x:A) then (p1:B) else (p2:A->B) (u:A)) /\
           (p1:B) IN (t:B->bool) /\
           (!(x:A).
                (x:A) IN (s:A->bool) ==> (p2:A->B) (x:A) IN (t:B->bool)) /\
           (!(x:A).
                ~((x:A) IN (s:A->bool))
                ==> (p2:A->B) (x:A) = (@(y:B). (T:bool))))
      ==> (!(x':A).
               (x':A) IN (x:A) INSERT (s:A->bool)
               ==> (f:A->B) (x':A) IN (t:B->bool)) /\
          (!(x':A).
               ~((x':A) IN (x:A) INSERT (s:A->bool))
               ==> (f:A->B) (x':A) = (@(y:B). (T:bool))) [30]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [LEFT_IMP_EXISTS_THM]),14,13,12,11,10,29;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (EQ_TAC),14,13,12,11,10,21,30;
    !(x':A->B).
        ((!(x'':A).
              (x'':A) IN (x:A) INSERT (s:A->bool)
              ==> (x':A->B) (x'':A) IN (t:B->bool)) /\
         (!(x'':A).
              ~((x'':A) IN (x:A) INSERT (s:A->bool))
              ==> (x':A->B) (x'':A) = (@(y:B). (T:bool)))) =
        (?(p1:B) (p2:A->B).
             (x':A->B) =
             (\(u:A).
                  if (u:A) = (x:A) then (p1:B) else (p2:A->B) (u:A)) /\
             (p1:B) IN (t:B->bool) /\
             (!(x:A).
                  (x:A) IN (s:A->bool)
                  ==> (p2:A->B) (x:A) IN (t:B->bool)) /\
             (!(x:A).
                  ~((x:A) IN (s:A->bool))
                  ==> (p2:A->B) (x:A) = (@(y:B). (T:bool)))) [31]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "f:A->B")),14,13,12,11,10,15;
    !(x':A->B).
        ((!(x'':A).
              (x'':A) IN (x:A) INSERT (s:A->bool)
              ==> (x':A->B) (x'':A) IN (t:B->bool)) /\
         (!(x'':A).
              ~((x'':A) IN (x:A) INSERT (s:A->bool))
              ==> (x':A->B) (x'':A) = (@(y:B). (T:bool)))) =
        (?(p1:B) (p2:A->B).
             (x':A->B) =
             (\(u:A).
                  if (u:A) = (x:A) then (p1:B) else (p2:A->B) (u:A)) /\
             (?(y:B) (g:A->B).
                  (p1:B) = (y:B) /\
                  (p2:A->B) = (g:A->B) /\
                  (y:B) IN (t:B->bool) /\
                  (!(x:A).
                       (x:A) IN (s:A->bool)
                       ==> (g:A->B) (x:A) IN (t:B->bool)) /\
                  (!(x:A).
                       ~((x:A) IN (s:A->bool))
                       ==> (g:A->B) (x:A) = (@(y:B). (T:bool))))) [32]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; UNWIND_THM1]),14,13,12,11,10,31;
    !(x':A->B).
        ((!(x'':A).
              (x'':A) IN (x:A) INSERT (s:A->bool)
              ==> (x':A->B) (x'':A) IN (t:B->bool)) /\
         (!(x'':A).
              ~((x'':A) IN (x:A) INSERT (s:A->bool))
              ==> (x':A->B) (x'':A) = (@(y:B). (T:bool)))) =
        (?(x'':B#(A->B)).
             (x':A->B) =
             (\((y:B),(g:A->B)) (u:A).
                  if (u:A) = (x:A) then (y:B) else (g:A->B) (u:A))
             (x'':B#(A->B)) /\
             (?(y:B) (g:A->B).
                  (x'':B#(A->B)) = (y:B),(g:A->B) /\
                  (y:B) IN (t:B->bool) /\
                  (!(x:A).
                       (x:A) IN (s:A->bool)
                       ==> (g:A->B) (x:A) IN (t:B->bool)) /\
                  (!(x:A).
                       ~((x:A) IN (s:A->bool))
                       ==> (g:A->B) (x:A) = (@(y:B). (T:bool))))) [33]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ; EXISTS_PAIR_THM; GSYM CONJ_ASSOC]),14,13,12,11,10,32;
    !(x':A->B).
        ((!(x'':A).
              (x'':A) IN (x:A) INSERT (s:A->bool)
              ==> (x':A->B) (x'':A) IN (t:B->bool)) /\
         (!(x'':A).
              ~((x'':A) IN (x:A) INSERT (s:A->bool))
              ==> (x':A->B) (x'':A) = (@(y:B). (T:bool)))) =
        (?(x'':B#(A->B)).
             (x':A->B) =
             (\((y:B),(g:A->B)) (u:A).
                  if (u:A) = (x:A) then (y:B) else (g:A->B) (u:A))
             (x'':B#(A->B)) /\
             (?(y:B) (g:A->B).
                  ((y:B) IN (t:B->bool) /\
                   (!(x:A).
                        (x:A) IN (s:A->bool)
                        ==> (g:A->B) (x:A) IN (t:B->bool)) /\
                   (!(x:A).
                        ~((x:A) IN (s:A->bool))
                        ==> (g:A->B) (x:A) = (@(y:B). (T:bool)))) /\
                  (x'':B#(A->B)) = (y:B),(g:A->B))) [34]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "(a /\\ b /\\ c) /\\ d <=> d /\\ a /\\ b /\\ c")]),14,13,12,11,10,33;
    (x:A) INSERT (s:A->bool) --> (t:B->bool) =
    (IMAGE:(B#(A->B)->A->B)->(B#(A->B)->bool)->(A->B)->bool)
    (\((y:B),(g:A->B)) (u:A).
         if (u:A) = (x:A) then (y:B) else (g:A->B) (u:A))
    {(y:B),(g:A->B) | (y:B) IN (t:B->bool) /\
                      (g:A->B) IN (s:A->bool) --> (t:B->bool)} [35]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE; funspace; IN_ELIM_THM]),14,13,12,11,10,34;
    !(p1:B) (p1':B) (p2:A->B) (p2':A->B).
        ((p1:B) IN (t:B->bool) /\
         (!(x:A).
              (x:A) IN (s:A->bool) ==> (p2:A->B) (x:A) IN (t:B->bool)) /\
         (!(x:A).
              ~((x:A) IN (s:A->bool))
              ==> (p2:A->B) (x:A) = (@(y:B). (T:bool)))) /\
        ((p1':B) IN (t:B->bool) /\
         (!(x:A).
              (x:A) IN (s:A->bool) ==> (p2':A->B) (x:A) IN (t:B->bool)) /\
         (!(x:A).
              ~((x:A) IN (s:A->bool))
              ==> (p2':A->B) (x:A) = (@(y:B). (T:bool)))) /\
        (!(x':A).
             (if (x':A) = (x:A) then (p1:B) else (p2:A->B) (x':A)) =
             (if (x':A) = (x:A) then (p1':B) else (p2':A->B) (x':A)))
        ==> (p1:B) = (p1':B) /\
            (!(x:A). (p2:A->B) (x:A) = (p2':A->B) (x:A)) [36]
    proof
      let p1 p1' be B;
      let p2 p2' be A->B;
      (!(x':A).
           (if (x':A) = (x:A) then (p1:B) else (p2:A->B) (x':A)) =
           (if (x':A) = (x:A) then (p1':B) else (p2':A->B) (x':A)))
      ==> (!(x:A).
               ~((x:A) IN (s:A->bool))
               ==> (p2':A->B) (x:A) = (@(y:B). (T:bool)))
      ==> (!(x:A).
               (x:A) IN (s:A->bool) ==> (p2':A->B) (x:A) IN (t:B->bool))
      ==> (p1':B) IN (t:B->bool)
      ==> (!(x:A).
               ~((x:A) IN (s:A->bool))
               ==> (p2:A->B) (x:A) = (@(y:B). (T:bool)))
      ==> (!(x:A).
               (x:A) IN (s:A->bool) ==> (p2:A->B) (x:A) IN (t:B->bool))
      ==> (p1:B) IN (t:B->bool)
      ==> (p1:B) = (p1':B) /\
          (!(x:A). (p2:A->B) (x:A) = (p2':A->B) (x:A)) [37]
      proof
        assume !(x':A).
                   (if (x':A) = (x:A) then (p1:B) else (p2:A->B) (x':A)) =
                   (if (x':A) = (x:A)
                    then (p1':B)
                    else (p2':A->B) (x':A)) [38];
        assume !(x:A).
                   ~((x:A) IN (s:A->bool))
                   ==> (p2':A->B) (x:A) = (@(y:B). (T:bool)) [39];
        assume !(x:A).
                   (x:A) IN (s:A->bool)
                   ==> (p2':A->B) (x:A) IN (t:B->bool) [40];
        assume (p1':B) IN (t:B->bool) [41];
        assume !(x:A).
                   ~((x:A) IN (s:A->bool))
                   ==> (p2:A->B) (x:A) = (@(y:B). (T:bool)) [42];
        assume !(x:A).
                   (x:A) IN (s:A->bool)
                   ==> (p2:A->B) (x:A) IN (t:B->bool) [43];
        assume (p1:B) IN (t:B->bool) [44];
        (p1:B) = (p1':B) [45]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_INSERT]),14,13,12,11,10,44,43,42,41,40,39,38;
        !(u:A). (p2:A->B) (u:A) = (p2':A->B) (u:A) [46]
        proof
          let u be A;
          (u:A) = (x:A) ==> (p2:A->B) (u:A) = (p2':A->B) (u:A) [47]
          proof
            assume (u:A) = (x:A) [48];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),14,13,12,11,10,44,43,42,41,40,39,38,48;
          ~((u:A) = (x:A)) ==> (p2:A->B) (u:A) = (p2':A->B) (u:A) [49]
          proof
            assume ~((u:A) = (x:A)) [50];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),14,13,12,11,10,44,43,42,41,40,39,38,50;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "u:A = x")),14,13,12,11,10,44,43,42,41,40,39,38,47,49;
        !(x:A). (p2:A->B) (x:A) = (p2':A->B) (x:A) [51]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "u:A")),14,13,12,11,10,44,43,42,41,40,39,38,46;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),14,13,12,11,10,44,43,42,41,40,39,38,45,51;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),14,13,12,11,10,37;
    !(p1:B) (p2:A->B) (p1':B) (p2':A->B).
        ((p1:B) IN (t:B->bool) /\
         (!(x:A).
              (x:A) IN (s:A->bool) ==> (p2:A->B) (x:A) IN (t:B->bool)) /\
         (!(x:A).
              ~((x:A) IN (s:A->bool))
              ==> (p2:A->B) (x:A) = (@(y:B). (T:bool)))) /\
        ((p1':B) IN (t:B->bool) /\
         (!(x:A).
              (x:A) IN (s:A->bool) ==> (p2':A->B) (x:A) IN (t:B->bool)) /\
         (!(x:A).
              ~((x:A) IN (s:A->bool))
              ==> (p2':A->B) (x:A) = (@(y:B). (T:bool)))) /\
        (!(x':A).
             (if (x':A) = (x:A) then (p1:B) else (p2:A->B) (x':A)) =
             (if (x':A) = (x:A) then (p1':B) else (p2':A->B) (x':A)))
        ==> (p1:B) = (p1':B) /\
            (!(x:A). (p2:A->B) (x:A) = (p2':A->B) (x:A)) [52]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),14,13,12,11,10,36;
    !(p1:B) (p2:A->B) (p1':B) (p2':A->B).
        ((p1:B) IN (t:B->bool) /\
         (p2:A->B) IN (s:A->bool) --> (t:B->bool)) /\
        ((p1':B) IN (t:B->bool) /\
         (p2':A->B) IN (s:A->bool) --> (t:B->bool)) /\
        (\(u:A). if (u:A) = (x:A) then (p1:B) else (p2:A->B) (u:A)) =
        (\(u:A). if (u:A) = (x:A) then (p1':B) else (p2':A->B) (u:A))
        ==> (p1:B) = (p1':B) /\ (p2:A->B) = (p2':A->B) [53]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; funspace; IN_ELIM_THM]),14,13,12,11,10,52;
    !(p1:B) (p2:A->B) (p1':B) (p2':A->B).
        (?(y:B) (g:A->B).
             (p1:B) = (y:B) /\
             (p2:A->B) = (g:A->B) /\
             (y:B) IN (t:B->bool) /\
             (g:A->B) IN (s:A->bool) --> (t:B->bool)) /\
        (?(y:B) (g:A->B).
             (p1':B) = (y:B) /\
             (p2':A->B) = (g:A->B) /\
             (y:B) IN (t:B->bool) /\
             (g:A->B) IN (s:A->bool) --> (t:B->bool)) /\
        (\(u:A). if (u:A) = (x:A) then (p1:B) else (p2:A->B) (u:A)) =
        (\(u:A). if (u:A) = (x:A) then (p1':B) else (p2':A->B) (u:A))
        ==> (p1:B) = (p1':B) /\ (p2:A->B) = (p2':A->B) [54]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; UNWIND_THM1]),14,13,12,11,10,53;
    !(p1:B) (p2:A->B) (p1':B) (p2':A->B).
        (?(y:B) (g:A->B).
             (p1:B),(p2:A->B) = (y:B),(g:A->B) /\
             (y:B) IN (t:B->bool) /\
             (g:A->B) IN (s:A->bool) --> (t:B->bool)) /\
        (?(y:B) (g:A->B).
             (p1':B),(p2':A->B) = (y:B),(g:A->B) /\
             (y:B) IN (t:B->bool) /\
             (g:A->B) IN (s:A->bool) --> (t:B->bool)) /\
        (\(u:A). if (u:A) = (x:A) then (p1:B) else (p2:A->B) (u:A)) =
        (\(u:A). if (u:A) = (x:A) then (p1':B) else (p2':A->B) (u:A))
        ==> (p1:B),(p2:A->B) = (p1':B),(p2':A->B) [55]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ; EXISTS_PAIR_THM; GSYM CONJ_ASSOC]),14,13,12,11,10,54;
    !(p1:B) (p2:A->B) (p1':B) (p2':A->B).
        (?(y:B) (g:A->B).
             ((y:B) IN (t:B->bool) /\
              (g:A->B) IN (s:A->bool) --> (t:B->bool)) /\
             (p1:B),(p2:A->B) = (y:B),(g:A->B)) /\
        (?(y:B) (g:A->B).
             ((y:B) IN (t:B->bool) /\
              (g:A->B) IN (s:A->bool) --> (t:B->bool)) /\
             (p1':B),(p2':A->B) = (y:B),(g:A->B)) /\
        (\(u:A). if (u:A) = (x:A) then (p1:B) else (p2:A->B) (u:A)) =
        (\(u:A). if (u:A) = (x:A) then (p1':B) else (p2':A->B) (u:A))
        ==> (p1:B),(p2:A->B) = (p1':B),(p2':A->B) [56]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "(a /\\ b) /\\ d <=> d /\\ a /\\ b")]),14,13,12,11,10,55;
    (((!) :(B#(A->B)->bool)->bool)
    (\(x' :B#(A->B)).
    (((!) :(B#(A->B)->bool)->bool)
     (\(y :B#(A->B)).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((IN) :B#(A->B)->(B#(A->B)->bool)->bool) (x' :B#(A->B)))
           ((GSPEC :(B#(A->B)->bool)->B#(A->B)->bool)
            (\(v :B#(A->B)).
             (((?) :(B->bool)->bool)
              (\(y :B).
               (((?) :((A->B)->bool)->bool)
                (\(g :A->B).
                 ((((SETSPEC :B#(A->B)->bool->B#(A->B)->bool)
                    (v :B#(A->B)))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :B->(B->bool)->bool) (y :B)) (t :B->bool)))
                    ((((IN) :(A->B)->((A->B)->bool)->bool) (g :A->B))
                     ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                       (s :A->bool)) (t :B->bool)))))
                  ((((,) :B->(A->B)->B#(A->B)) (y :B)) (g :A->B)))))))))))
         ((((/\) :bool->bool->bool)
           ((((IN) :B#(A->B)->(B#(A->B)->bool)->bool) (y :B#(A->B)))
            ((GSPEC :(B#(A->B)->bool)->B#(A->B)->bool)
             (\(v :B#(A->B)).
              (((?) :(B->bool)->bool)
               (\(y :B).
                (((?) :((A->B)->bool)->bool)
                 (\(g :A->B).
                  ((((SETSPEC :B#(A->B)->bool->B#(A->B)->bool)
                     (v :B#(A->B)))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :B->(B->bool)->bool) (y :B))
                       (t :B->bool)))
                     ((((IN) :(A->B)->((A->B)->bool)->bool) (g :A->B))
                      ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                        (s :A->bool)) (t :B->bool)))))
                   ((((,) :B->(A->B)->B#(A->B)) (y :B)) (g :A->B)))))))))))
          ((((=) :(A->B)->(A->B)->bool)
            (((GABS :((B#(A->B)->A->B)->bool)->B#(A->B)->A->B)
              (\(f :B#(A->B)->A->B).
               (((!) :(B->bool)->bool)
                (\(y :B).
                 (((!) :((A->B)->bool)->bool)
                  (\(g :A->B).
                   (((GEQ :(A->B)->(A->B)->bool)
                     ((f :B#(A->B)->A->B)
                      ((((,) :B->(A->B)->B#(A->B)) (y :B)) (g :A->B))))
                    (\(u :A).
                     ((((COND :bool->B->B->B)
                        ((((=) :A->A->bool) (u :A)) (x :A))) (y :B))
                      ((g :A->B) (u :A))))))))))) (x' :B#(A->B))))
           (((GABS :((B#(A->B)->A->B)->bool)->B#(A->B)->A->B)
             (\(f :B#(A->B)->A->B).
              (((!) :(B->bool)->bool)
               (\(y :B).
                (((!) :((A->B)->bool)->bool)
                 (\(g :A->B).
                  (((GEQ :(A->B)->(A->B)->bool)
                    ((f :B#(A->B)->A->B)
                     ((((,) :B->(A->B)->B#(A->B)) (y :B)) (g :A->B))))
                   (\(u :A).
                    ((((COND :bool->B->B->B)
                       ((((=) :A->A->bool) (u :A)) (x :A))) (y :B))
                     ((g :A->B) (u :A))))))))))) (y :B#(A->B)))))))
       ((((=) :B#(A->B)->B#(A->B)->bool) (x' :B#(A->B))) (y :B#(A->B)))))))) [57]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM; IN_ELIM_THM]),14,13,12,11,10,56;
    (t:B->bool) HAS_SIZE (n:num) /\
    (s:A->bool) --> (t:B->bool) HAS_SIZE
    (n:num) EXP (CARD:(A->bool)->num) (s:A->bool) [58]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC []),14,13,12,10;
    {(y:B),(g:A->B) | (y:B) IN (t:B->bool) /\
                      (g:A->B) IN (s:A->bool) --> (t:B->bool)} HAS_SIZE
    (n:num) * (n:num) EXP (CARD:(A->bool)->num) (s:A->bool) [59]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_PRODUCT),14,13,12,10,58;
    {(y:B),(g:A->B) | (y:B) IN (t:B->bool) /\
                      (g:A->B) IN (s:A->bool) --> (t:B->bool)} HAS_SIZE
    (n:num) EXP (CARD:(A->bool)->num) ((x:A) INSERT (s:A->bool)) [60]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_CLAUSES; EXP]),14,13,12,10,59;
    {(y:B),(g:A->B) | (y:B) IN (t:B->bool) /\
                      (g:A->B) IN (s:A->bool) --> (t:B->bool)} HAS_SIZE
    (n:num) EXP (m:num) [61]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) SUBST_ALL_TAC SYM)),14,13,12,11,10,60;
    ((((/\) :bool->bool->bool)
      (((!) :(B#(A->B)->bool)->bool)
       (\(x' :B#(A->B)).
        (((!) :(B#(A->B)->bool)->bool)
         (\(y :B#(A->B)).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((IN) :B#(A->B)->(B#(A->B)->bool)->bool)
                (x' :B#(A->B)))
               ((GSPEC :(B#(A->B)->bool)->B#(A->B)->bool)
                (\(v :B#(A->B)).
                 (((?) :(B->bool)->bool)
                  (\(y :B).
                   (((?) :((A->B)->bool)->bool)
                    (\(g :A->B).
                     ((((SETSPEC :B#(A->B)->bool->B#(A->B)->bool)
                        (v :B#(A->B)))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :B->(B->bool)->bool) (y :B))
                          (t :B->bool)))
                        ((((IN) :(A->B)->((A->B)->bool)->bool)
                          (g :A->B))
                         ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                           (s :A->bool)) (t :B->bool)))))
                      ((((,) :B->(A->B)->B#(A->B)) (y :B)) (g :A->B)))))))))))
             ((((/\) :bool->bool->bool)
               ((((IN) :B#(A->B)->(B#(A->B)->bool)->bool)
                 (y :B#(A->B)))
                ((GSPEC :(B#(A->B)->bool)->B#(A->B)->bool)
                 (\(v :B#(A->B)).
                  (((?) :(B->bool)->bool)
                   (\(y :B).
                    (((?) :((A->B)->bool)->bool)
                     (\(g :A->B).
                      ((((SETSPEC :B#(A->B)->bool->B#(A->B)->bool)
                         (v :B#(A->B)))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :B->(B->bool)->bool) (y :B))
                           (t :B->bool)))
                         ((((IN) :(A->B)->((A->B)->bool)->bool)
                           (g :A->B))
                          ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                            (s :A->bool)) (t :B->bool)))))
                       ((((,) :B->(A->B)->B#(A->B)) (y :B)) (g :A->B)))))))))))
              ((((=) :(A->B)->(A->B)->bool)
                (((GABS :((B#(A->B)->A->B)->bool)->B#(A->B)->A->B)
                  (\(f :B#(A->B)->A->B).
                   (((!) :(B->bool)->bool)
                    (\(y :B).
                     (((!) :((A->B)->bool)->bool)
                      (\(g :A->B).
                       (((GEQ :(A->B)->(A->B)->bool)
                         ((f :B#(A->B)->A->B)
                          ((((,) :B->(A->B)->B#(A->B)) (y :B))
                           (g :A->B))))
                        (\(u :A).
                         ((((COND :bool->B->B->B)
                            ((((=) :A->A->bool) (u :A)) (x :A)))
                           (y :B)) ((g :A->B) (u :A)))))))))))
                 (x' :B#(A->B))))
               (((GABS :((B#(A->B)->A->B)->bool)->B#(A->B)->A->B)
                 (\(f :B#(A->B)->A->B).
                  (((!) :(B->bool)->bool)
                   (\(y :B).
                    (((!) :((A->B)->bool)->bool)
                     (\(g :A->B).
                      (((GEQ :(A->B)->(A->B)->bool)
                        ((f :B#(A->B)->A->B)
                         ((((,) :B->(A->B)->B#(A->B)) (y :B))
                          (g :A->B))))
                       (\(u :A).
                        ((((COND :bool->B->B->B)
                           ((((=) :A->A->bool) (u :A)) (x :A))) (y :B))
                         ((g :A->B) (u :A))))))))))) (y :B#(A->B)))))))
           ((((=) :B#(A->B)->B#(A->B)->bool) (x' :B#(A->B)))
            (y :B#(A->B)))))))))
     ((((HAS_SIZE) :(B#(A->B)->bool)->num->bool)
       ((GSPEC :(B#(A->B)->bool)->B#(A->B)->bool)
        (\(v :B#(A->B)).
         (((?) :(B->bool)->bool)
          (\(y :B).
           (((?) :((A->B)->bool)->bool)
            (\(g :A->B).
             ((((SETSPEC :B#(A->B)->bool->B#(A->B)->bool)
                (v :B#(A->B)))
               ((((/\) :bool->bool->bool)
                 ((((IN) :B->(B->bool)->bool) (y :B)) (t :B->bool)))
                ((((IN) :(A->B)->((A->B)->bool)->bool) (g :A->B))
                 ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                   (s :A->bool)) (t :B->bool)))))
              ((((,) :B->(A->B)->B#(A->B)) (y :B)) (g :A->B))))))))))
      ((((EXP) :num->num->num) (n :num)) (m :num)))) [62]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),14,13,12,11,10,57,61;
    (IMAGE:(B#(A->B)->A->B)->(B#(A->B)->bool)->(A->B)->bool)
    (\((y:B),(g:A->B)) (u:A).
         if (u:A) = (x:A) then (y:B) else (g:A->B) (u:A))
    {(y:B),(g:A->B) | (y:B) IN (t:B->bool) /\
                      (g:A->B) IN (s:A->bool) --> (t:B->bool)} HAS_SIZE
    (n:num) EXP (m:num) [63]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),14,13,12,11,10,62;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(x INSERT s) --> t =\n        IMAGE (\\(y:B,g) u:A. if u = x then y else g(u))\n              {y,g | y IN t /\\ g IN s --> t}")
  SUBST1_TAC),14,13,12,11,10,35,63;
  !(x:A) (s:A->bool).
      (!(t:B->bool) (m:num) (n:num).
           (CARD:(A->bool)->num) (s:A->bool) = (m:num) /\
           (t:B->bool) HAS_SIZE (n:num)
           ==> (s:A->bool) --> (t:B->bool) HAS_SIZE (n:num) EXP (m:num)) /\
      ~((x:A) IN (s:A->bool)) /\
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (!(t:B->bool) (m:num) (n:num).
               (CARD:(A->bool)->num) ((x:A) INSERT (s:A->bool)) =
               (m:num) /\
               (t:B->bool) HAS_SIZE (n:num)
               ==> (x:A) INSERT (s:A->bool) --> (t:B->bool) HAS_SIZE
                   (n:num) EXP (m:num)) [64]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),9;
  !(x:A) (s:A->bool).
      (!(t:B->bool) (m:num) (n:num).
           (CARD:(A->bool)->num) (s:A->bool) = (m:num) /\
           (FINITE:(B->bool)->bool) (t:B->bool) /\
           (CARD:(B->bool)->num) (t:B->bool) = (n:num)
           ==> (FINITE:((A->B)->bool)->bool)
               ((s:A->bool) --> (t:B->bool)) /\
               (CARD:((A->B)->bool)->num) ((s:A->bool) --> (t:B->bool)) =
               (n:num) EXP (m:num)) /\
      ~((x:A) IN (s:A->bool)) /\
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (!(t:B->bool) (m:num) (n:num).
               (CARD:(A->bool)->num) ((x:A) INSERT (s:A->bool)) =
               (m:num) /\
               (FINITE:(B->bool)->bool) (t:B->bool) /\
               (CARD:(B->bool)->num) (t:B->bool) = (n:num)
               ==> (FINITE:((A->B)->bool)->bool)
                   ((x:A) INSERT (s:A->bool) --> (t:B->bool)) /\
                   (CARD:((A->B)->bool)->num)
                   ((x:A) INSERT (s:A->bool) --> (t:B->bool)) =
                   (n:num) EXP (m:num)) [65]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM HAS_SIZE]),64;
  (!(t:B->bool) (m:num) (n:num).
       (CARD:(A->bool)->num) {} = (m:num) /\
       (FINITE:(B->bool)->bool) (t:B->bool) /\
       (CARD:(B->bool)->num) (t:B->bool) = (n:num)
       ==> (FINITE:((A->B)->bool)->bool) ({} --> (t:B->bool)) /\
           (CARD:((A->B)->bool)->num) ({} --> (t:B->bool)) =
           (n:num) EXP (m:num)) /\
  (!(x:A) (s:A->bool).
       (!(t:B->bool) (m:num) (n:num).
            (CARD:(A->bool)->num) (s:A->bool) = (m:num) /\
            (FINITE:(B->bool)->bool) (t:B->bool) /\
            (CARD:(B->bool)->num) (t:B->bool) = (n:num)
            ==> (FINITE:((A->B)->bool)->bool)
                ((s:A->bool) --> (t:B->bool)) /\
                (CARD:((A->B)->bool)->num)
                ((s:A->bool) --> (t:B->bool)) =
                (n:num) EXP (m:num)) /\
       ~((x:A) IN (s:A->bool)) /\
       (FINITE:(A->bool)->bool) (s:A->bool)
       ==> (!(t:B->bool) (m:num) (n:num).
                (CARD:(A->bool)->num) ((x:A) INSERT (s:A->bool)) =
                (m:num) /\
                (FINITE:(B->bool)->bool) (t:B->bool) /\
                (CARD:(B->bool)->num) (t:B->bool) = (n:num)
                ==> (FINITE:((A->B)->bool)->bool)
                    ((x:A) INSERT (s:A->bool) --> (t:B->bool)) /\
                    (CARD:((A->B)->bool)->num)
                    ((x:A) INSERT (s:A->bool) --> (t:B->bool)) =
                    (n:num) EXP (m:num))) [66]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),8,65;
  !(s:A->bool).
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (!(t:B->bool) (m:num) (n:num).
               (CARD:(A->bool)->num) (s:A->bool) = (m:num) /\
               (FINITE:(B->bool)->bool) (t:B->bool) /\
               (CARD:(B->bool)->num) (t:B->bool) = (n:num)
               ==> (FINITE:((A->B)->bool)->bool)
                   ((s:A->bool) --> (t:B->bool)) /\
                   (CARD:((A->B)->bool)->num)
                   ((s:A->bool) --> (t:B->bool)) =
                   (n:num) EXP (m:num)) [67]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),66;
  !(s:A->bool) (t:B->bool) (m:num) (n:num).
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (CARD:(A->bool)->num) (s:A->bool) = (m:num) /\
          (FINITE:(B->bool)->bool) (t:B->bool) /\
          (CARD:(B->bool)->num) (t:B->bool) = (n:num)
      ==> (FINITE:((A->B)->bool)->bool) ((s:A->bool) --> (t:B->bool)) /\
          (CARD:((A->B)->bool)->num) ((s:A->bool) --> (t:B->bool)) =
          (n:num) EXP (m:num) [68]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),67;
  !(s:A->bool) (t:B->bool) (m:num) (n:num).
      (FINITE:(A->bool)->bool) (s:A->bool) /\
      (CARD:(A->bool)->num) (s:A->bool) = (m:num) /\
      (FINITE:(B->bool)->bool) (t:B->bool) /\
      (CARD:(B->bool)->num) (t:B->bool) = (n:num)
      ==> (FINITE:((A->B)->bool)->bool) ((s:A->bool) --> (t:B->bool)) /\
          (CARD:((A->B)->bool)->num) ((s:A->bool) --> (t:B->bool)) =
          (n:num) EXP (m:num) [69]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [IMP_CONJ]),68;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HAS_SIZE; GSYM CONJ_ASSOC]),69;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The restriction to injective functions.                                   *)
(* ------------------------------------------------------------------------- *)

let FACT_DIVIDES = Miz3_inline.prove
 (`!m n. m <= n ==> ?d. FACT(n) = d * FACT(m)`,
  ("@binding:100/birthday.ml:75:4:FACT_DIVIDES:0", {miz|!(m:num) (n:num).
    (m:num) <= (n:num)
    ==> (?(d:num).
             (FACT:num->num) (n:num) =
             (d:num) * (FACT:num->num) (m:num)) [1]
proof
  !(m:num) (n:num) (d:num).
      (n:num) = (m:num) + (d:num)
      ==> (?(d:num).
               (FACT:num->num) (n:num) =
               (d:num) * (FACT:num->num) (m:num)) [2]
  proof
    let m be num;
    ?(d':num).
        (FACT:num->num) (m:num) = (d':num) * (FACT:num->num) (m:num) [3]
      by ASM_MESON_TAC [MULT_AC; MULT_CLAUSES];
    ?(d':num).
        (FACT:num->num) ((m:num) + 0) =
        (d':num) * (FACT:num->num) (m:num) [4]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ADD_CLAUSES; FACT]),3;
    !(d:num).
        (?(d':num).
             (FACT:num->num) ((m:num) + (d:num)) =
             (d':num) * (FACT:num->num) (m:num))
        ==> (?(d':num).
                 (FACT:num->num) ((m:num) + (SUC:num->num) (d:num)) =
                 (d':num) * (FACT:num->num) (m:num)) [5]
    proof
      let d be num;
      assume ?(d':num).
             (FACT:num->num) ((m:num) + (d:num)) =
             (d':num) * (FACT:num->num) (m:num) [6];
      ?(d':num).
          (SUC:num->num) ((m:num) + (d:num)) *
          (FACT:num->num) ((m:num) + (d:num)) =
          (d':num) * (FACT:num->num) (m:num) [7]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [MULT_AC; MULT_CLAUSES]),6;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ADD_CLAUSES; FACT]),6,7;
    !(d:num).
        ?(d':num).
            (FACT:num->num) ((m:num) + (d:num)) =
            (d':num) * (FACT:num->num) (m:num) [8]
      by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),4,5;
    !(d:num) (n:num).
        (n:num) = (m:num) + (d:num)
        ==> (?(d:num).
                 (FACT:num->num) (n:num) =
                 (d:num) * (FACT:num->num) (m:num)) [9]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LEFT_FORALL_IMP_THM; EXISTS_REFL]),8;
  qed by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),9;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LE_EXISTS; LEFT_IMP_EXISTS_THM]),2;
|miz}));;

let FACT_DIV_MULT = Miz3_inline.prove
 (`!m n. m <= n ==> FACT n = (FACT(n) DIV FACT(m)) * FACT(m)`,
  ("@binding:100/birthday.ml:83:4:FACT_DIV_MULT:0", {miz|!(m:num) (n:num).
    (m:num) <= (n:num)
    ==> (FACT:num->num) (n:num) =
        (FACT:num->num) (n:num) DIV (FACT:num->num) (m:num) *
        (FACT:num->num) (m:num) [1]
proof
  !(n:num) (m:num).
      (m:num) <= (n:num)
      ==> (FACT:num->num) (n:num) =
          (FACT:num->num) (n:num) DIV (FACT:num->num) (m:num) *
          (FACT:num->num) (m:num) [2]
  proof
    let n m be num;
    !(d:num).
        (FACT:num->num) (n:num) = (d:num) * (FACT:num->num) (m:num)
        ==> (FACT:num->num) (n:num) =
            (FACT:num->num) (n:num) DIV (FACT:num->num) (m:num) *
            (FACT:num->num) (m:num) [3]
    proof
      let d be num;
      assume (FACT:num->num) (n:num) =
             (d:num) * (FACT:num->num) (m:num) [4];
      (d:num) * (FACT:num->num) (m:num) =
      ((FACT:num->num) (m:num) * (d:num)) DIV (FACT:num->num) (m:num) *
      (FACT:num->num) (m:num) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [DIV_MULT; GSYM LT_NZ; FACT_LT]),4;
      (d:num) * (FACT:num->num) (m:num) =
      ((d:num) * (FACT:num->num) (m:num)) DIV (FACT:num->num) (m:num) *
      (FACT:num->num) (m:num) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC ((o) ((o) RAND_CONV LAND_CONV) ONCE_DEPTH_CONV) [MULT_SYM]),4,5;
    qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC []),4,6;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) STRIP_ASSUME_TAC (MATCH_MP FACT_DIVIDES))),3;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
|miz}));;

let HAS_SIZE_FUNSPACE_INJECTIVE = Miz3_inline.prove
 (`!s:A->bool t:B->bool m n.
        s HAS_SIZE m /\ t HAS_SIZE n
        ==> {f | f IN (s --> t) /\
                 (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y)}
            HAS_SIZE (if n < m then 0 else (FACT n) DIV (FACT(n - m)))`,
  ("@binding:100/birthday.ml:90:4:HAS_SIZE_FUNSPACE_INJECTIVE:0", {miz|!(s:A->bool) (t:B->bool) (m:num) (n:num).
    (s:A->bool) HAS_SIZE (m:num) /\ (t:B->bool) HAS_SIZE (n:num)
    ==> {(f:A->B) | (f:A->B) IN (s:A->bool) --> (t:B->bool) /\
                    (!(x:A) (y:A).
                         (x:A) IN (s:A->bool) /\
                         (y:A) IN (s:A->bool) /\
                         (f:A->B) (x:A) = (f:A->B) (y:A)
                         ==> (x:A) = (y:A))} HAS_SIZE
        (if (n:num) < (m:num)
         then 0
         else (FACT:num->num) (n:num) DIV
              (FACT:num->num) ((n:num) - (m:num))) [1]
proof
  (((!) :((B->bool)->bool)->bool)
   (\(t :B->bool).
    (((!) :(num->bool)->bool)
     (\(n :num).
      (((!) :(num->bool)->bool)
       (\(m :num).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((=) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
             (m :num)))
           ((((/\) :bool->bool->bool)
             ((FINITE :(B->bool)->bool) (t :B->bool)))
            ((((=) :num->num->bool)
              ((CARD :(B->bool)->num) (t :B->bool))) (n :num)))))
         ((((/\) :bool->bool->bool)
           ((FINITE :((A->B)->bool)->bool)
            ((GSPEC :((A->B)->bool)->(A->B)->bool)
             (\(v :A->B).
              (((?) :((A->B)->bool)->bool)
               (\(f :A->B).
                ((((SETSPEC :(A->B)->bool->(A->B)->bool) (v :A->B))
                  ((((IN) :(A->B)->((A->B)->bool)->bool) (f :A->B))
                   ((((INSERT) :(A->B)->((A->B)->bool)->(A->B)->bool)
                     (\(x :A).
                      (((@) :(B->bool)->B) (\(y :B). (T :bool)))))
                    (EMPTY :(A->B)->bool)))) (f :A->B))))))))
          ((((=) :num->num->bool)
            ((CARD :((A->B)->bool)->num)
             ((GSPEC :((A->B)->bool)->(A->B)->bool)
              (\(v :A->B).
               (((?) :((A->B)->bool)->bool)
                (\(f :A->B).
                 ((((SETSPEC :(A->B)->bool->(A->B)->bool) (v :A->B))
                   ((((IN) :(A->B)->((A->B)->bool)->bool) (f :A->B))
                    ((((INSERT) :(A->B)->((A->B)->bool)->(A->B)->bool)
                      (\(x :A).
                       (((@) :(B->bool)->B) (\(y :B). (T :bool)))))
                     (EMPTY :(A->B)->bool)))) (f :A->B))))))))
           ((((COND :bool->num->num->num)
              ((((<) :num->num->bool) (n :num)) (m :num))) (m :num))
            ((((DIV) :num->num->num) ((FACT :num->num) (n :num)))
             ((FACT :num->num)
              ((((-) :num->num->num) (n :num)) (m :num)))))))))))))) [2]
  proof
    let t be B->bool;
    let n m be num;
    ((((==>) :bool->bool->bool)
    ((((=) :num->num->bool) (n :num))
    ((CARD :(B->bool)->num) (t :B->bool))))
    ((((==>) :bool->bool->bool) ((FINITE :(B->bool)->bool) (t :B->bool)))
    ((((==>) :bool->bool->bool)
    ((((=) :num->num->bool) (m :num)) ((NUMERAL :num->num) (_0 :num))))
    ((((/\) :bool->bool->bool)
     ((FINITE :((A->B)->bool)->bool)
      ((GSPEC :((A->B)->bool)->(A->B)->bool)
       (\(v :A->B).
        (((?) :((A->B)->bool)->bool)
         (\(f :A->B).
          ((((SETSPEC :(A->B)->bool->(A->B)->bool) (v :A->B))
            ((((IN) :(A->B)->((A->B)->bool)->bool) (f :A->B))
             ((((INSERT) :(A->B)->((A->B)->bool)->(A->B)->bool)
               (\(x :A). (((@) :(B->bool)->B) (\(y :B). (T :bool)))))
              (EMPTY :(A->B)->bool)))) (f :A->B))))))))
    ((((=) :num->num->bool)
      ((CARD :((A->B)->bool)->num)
       ((GSPEC :((A->B)->bool)->(A->B)->bool)
        (\(v :A->B).
         (((?) :((A->B)->bool)->bool)
          (\(f :A->B).
           ((((SETSPEC :(A->B)->bool->(A->B)->bool) (v :A->B))
             ((((IN) :(A->B)->((A->B)->bool)->bool) (f :A->B))
              ((((INSERT) :(A->B)->((A->B)->bool)->(A->B)->bool)
                (\(x :A). (((@) :(B->bool)->B) (\(y :B). (T :bool)))))
               (EMPTY :(A->B)->bool)))) (f :A->B))))))))
     ((((COND :bool->num->num->num)
        ((((<) :num->num->bool) (n :num)) (m :num))) (m :num))
      ((((DIV) :num->num->num) ((FACT :num->num) (n :num)))
       ((FACT :num->num) ((((-) :num->num->num) (n :num)) (m :num)))))))))) [3]
    proof
      assume (n:num) = (CARD:(B->bool)->num) (t:B->bool) [4];
      assume (FINITE:(B->bool)->bool) (t:B->bool) [5];
      assume (m:num) = 0 [6];
      (SUC:num->num) 0 = 1 [7]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [ARITH]),6,5,4;
      (if (\(x:A). @(y:B). (T:bool)) IN {} then 0 else (SUC:num->num) 0) =
      (if (CARD:(B->bool)->num) (t:B->bool) < 0
       then 0
       else (FACT:num->num) ((CARD:(B->bool)->num) (t:B->bool)) DIV
            (FACT:num->num) ((CARD:(B->bool)->num) (t:B->bool) - 0)) [8]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SIMP_TAC [NOT_IN_EMPTY; LT; SUB_0; DIV_REFL; GSYM LT_NZ; FACT_LT]),6,5,4,7;
      (FINITE:((A->B)->bool)->bool) {(\(x:A). @(y:B). (T:bool))} /\
      (CARD:((A->B)->bool)->num) {(\(x:A). @(y:B). (T:bool))} =
      (if (n:num) < (m:num)
       then (m:num)
       else (FACT:num->num) (n:num) DIV
            (FACT:num->num) ((n:num) - (m:num))) [9]
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [FINITE_RULES; CARD_CLAUSES; FACT]),6,5,4,8;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [SET_RULE (parse_term "{x | x IN s} = s")]),6,5,4,9;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN ((o) STRIP_ASSUME_TAC GSYM)),3;
  (((!) :((B->bool)->bool)->bool)
   (\(t :B->bool).
    (((!) :(num->bool)->bool)
     (\(m :num).
      (((!) :(num->bool)->bool)
       (\(n :num).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((=) :num->num->bool) ((NUMERAL :num->num) (_0 :num)))
             (m :num)))
           ((((/\) :bool->bool->bool)
             ((FINITE :(B->bool)->bool) (t :B->bool)))
            ((((=) :num->num->bool)
              ((CARD :(B->bool)->num) (t :B->bool))) (n :num)))))
         ((((/\) :bool->bool->bool)
           ((FINITE :((A->B)->bool)->bool)
            ((GSPEC :((A->B)->bool)->(A->B)->bool)
             (\(v :A->B).
              (((?) :((A->B)->bool)->bool)
               (\(f :A->B).
                ((((SETSPEC :(A->B)->bool->(A->B)->bool) (v :A->B))
                  ((((IN) :(A->B)->((A->B)->bool)->bool) (f :A->B))
                   ((((INSERT) :(A->B)->((A->B)->bool)->(A->B)->bool)
                     (\(x :A).
                      (((@) :(B->bool)->B) (\(y :B). (T :bool)))))
                    (EMPTY :(A->B)->bool)))) (f :A->B))))))))
          ((((=) :num->num->bool)
            ((CARD :((A->B)->bool)->num)
             ((GSPEC :((A->B)->bool)->(A->B)->bool)
              (\(v :A->B).
               (((?) :((A->B)->bool)->bool)
                (\(f :A->B).
                 ((((SETSPEC :(A->B)->bool->(A->B)->bool) (v :A->B))
                   ((((IN) :(A->B)->((A->B)->bool)->bool) (f :A->B))
                    ((((INSERT) :(A->B)->((A->B)->bool)->(A->B)->bool)
                      (\(x :A).
                       (((@) :(B->bool)->B) (\(y :B). (T :bool)))))
                     (EMPTY :(A->B)->bool)))) (f :A->B))))))))
           ((((COND :bool->num->num->num)
              ((((<) :num->num->bool) (n :num)) (m :num))) (m :num))
            ((((DIV) :num->num->num) ((FACT :num->num) (n :num)))
             ((FACT :num->num)
              ((((-) :num->num->num) (n :num)) (m :num)))))))))))))) [10]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
  (((!) :((B->bool)->bool)->bool)
   (\(t :B->bool).
    (((!) :(num->bool)->bool)
     (\(m :num).
      (((!) :(num->bool)->bool)
       (\(n :num).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((=) :num->num->bool)
              ((CARD :(A->bool)->num) (EMPTY :A->bool))) (m :num)))
           ((((/\) :bool->bool->bool)
             ((FINITE :(B->bool)->bool) (t :B->bool)))
            ((((=) :num->num->bool)
              ((CARD :(B->bool)->num) (t :B->bool))) (n :num)))))
         ((((/\) :bool->bool->bool)
           ((FINITE :((A->B)->bool)->bool)
            ((GSPEC :((A->B)->bool)->(A->B)->bool)
             (\(v :A->B).
              (((?) :((A->B)->bool)->bool)
               (\(f :A->B).
                ((((SETSPEC :(A->B)->bool->(A->B)->bool) (v :A->B))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :(A->B)->((A->B)->bool)->bool) (f :A->B))
                     ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                       (EMPTY :A->bool)) (t :B->bool))))
                   (((!) :(A->bool)->bool)
                    (\(x :A).
                     (((!) :(A->bool)->bool)
                      (\(y :A).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((IN) :A->(A->bool)->bool) (x :A))
                            (EMPTY :A->bool)))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :A->(A->bool)->bool) (y :A))
                             (EMPTY :A->bool)))
                           ((((=) :B->B->bool) ((f :A->B) (x :A)))
                            ((f :A->B) (y :A))))))
                        ((((=) :A->A->bool) (x :A)) (y :A)))))))))
                 (f :A->B))))))))
          ((((=) :num->num->bool)
            ((CARD :((A->B)->bool)->num)
             ((GSPEC :((A->B)->bool)->(A->B)->bool)
              (\(v :A->B).
               (((?) :((A->B)->bool)->bool)
                (\(f :A->B).
                 ((((SETSPEC :(A->B)->bool->(A->B)->bool) (v :A->B))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :(A->B)->((A->B)->bool)->bool) (f :A->B))
                      ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                        (EMPTY :A->bool)) (t :B->bool))))
                    (((!) :(A->bool)->bool)
                     (\(x :A).
                      (((!) :(A->bool)->bool)
                       (\(y :A).
                        ((((==>) :bool->bool->bool)
                          ((((/\) :bool->bool->bool)
                            ((((IN) :A->(A->bool)->bool) (x :A))
                             (EMPTY :A->bool)))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :A->(A->bool)->bool) (y :A))
                              (EMPTY :A->bool)))
                            ((((=) :B->B->bool) ((f :A->B) (x :A)))
                             ((f :A->B) (y :A))))))
                         ((((=) :A->A->bool) (x :A)) (y :A)))))))))
                  (f :A->B))))))))
           ((((COND :bool->num->num->num)
              ((((<) :num->num->bool) (n :num)) (m :num)))
             ((NUMERAL :num->num) (_0 :num)))
            ((((DIV) :num->num->num) ((FACT :num->num) (n :num)))
             ((FACT :num->num)
              ((((-) :num->num->num) (n :num)) (m :num)))))))))))))) [11]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [CARD_CLAUSES; FINITE_RULES; FUNSPACE_EMPTY; NOT_IN_EMPTY]),10;
  !(t:B->bool) (x:A) (s:A->bool) (n:num) (m:num).
      (t:B->bool) HAS_SIZE (n:num)
      ==> (CARD:(A->bool)->num) ((x:A) INSERT (s:A->bool)) = (m:num)
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> ~((x:A) IN (s:A->bool))
      ==> (!(t:B->bool) (m:num) (n:num).
               (CARD:(A->bool)->num) (s:A->bool) = (m:num) /\
               (t:B->bool) HAS_SIZE (n:num)
               ==> {(f:A->B) | (f:A->B) IN (s:A->bool) --> (t:B->bool) /\
                               (!(x:A) (y:A).
                                    (x:A) IN (s:A->bool) /\
                                    (y:A) IN (s:A->bool) /\
                                    (f:A->B) (x:A) = (f:A->B) (y:A)
                                    ==> (x:A) = (y:A))} HAS_SIZE
                   (if (n:num) < (m:num)
                    then 0
                    else (FACT:num->num) (n:num) DIV
                         (FACT:num->num) ((n:num) - (m:num))))
      ==> {(f:A->B) | (f:A->B) IN
                      (x:A) INSERT (s:A->bool) --> (t:B->bool) /\
                      (!(x':A) (y:A).
                           (x':A) IN (x:A) INSERT (s:A->bool) /\
                           (y:A) IN (x:A) INSERT (s:A->bool) /\
                           (f:A->B) (x':A) = (f:A->B) (y:A)
                           ==> (x':A) = (y:A))} HAS_SIZE
          (if (n:num) < (m:num)
           then 0
           else (FACT:num->num) (n:num) DIV
                (FACT:num->num) ((n:num) - (m:num))) [12]
  proof
    let t be B->bool;
    let x be A;
    let s be A->bool;
    let n m be num;
    assume (t:B->bool) HAS_SIZE (n:num) [13];
    assume (CARD:(A->bool)->num) ((x:A) INSERT (s:A->bool)) = (m:num) [14];
    assume (FINITE:(A->bool)->bool) (s:A->bool) [15];
    assume ~((x:A) IN (s:A->bool)) [16];
    assume !(t:B->bool) (m:num) (n:num).
               (CARD:(A->bool)->num) (s:A->bool) = (m:num) /\
               (t:B->bool) HAS_SIZE (n:num)
               ==> {(f:A->B) | (f:A->B) IN (s:A->bool) --> (t:B->bool) /\
                               (!(x:A) (y:A).
                                    (x:A) IN (s:A->bool) /\
                                    (y:A) IN (s:A->bool) /\
                                    (f:A->B) (x:A) = (f:A->B) (y:A)
                                    ==> (x:A) = (y:A))} HAS_SIZE
                   (if (n:num) < (m:num)
                    then 0
                    else (FACT:num->num) (n:num) DIV
                         (FACT:num->num) ((n:num) - (m:num))) [17];
    !(f:A->B).
        ((!(x':A).
              (x':A) IN (x:A) INSERT (s:A->bool)
              ==> (f:A->B) (x':A) IN (t:B->bool)) /\
         (!(x':A).
              ~((x':A) IN (x:A) INSERT (s:A->bool))
              ==> (f:A->B) (x':A) = (@(y:B). (T:bool))) /\
         (!(u:A) (v:A).
              (u:A) IN (x:A) INSERT (s:A->bool) /\
              (v:A) IN (x:A) INSERT (s:A->bool) /\
              (f:A->B) (u:A) = (f:A->B) (v:A)
              ==> (u:A) = (v:A))) =
        (?(p1:B) (p2:A->B).
             (f:A->B) =
             (\(u:A).
                  if (u:A) = (x:A) then (p1:B) else (p2:A->B) (u:A)) /\
             (p1:B) IN (t:B->bool) /\
             (!(x:A).
                  (x:A) IN (s:A->bool)
                  ==> (p2:A->B) (x:A) IN (t:B->bool) DELETE (p1:B)) /\
             (!(x:A).
                  ~((x:A) IN (s:A->bool))
                  ==> (p2:A->B) (x:A) = (@(y:B). (T:bool))) /\
             (!(u:A) (v:A).
                  (u:A) IN (s:A->bool) /\
                  (v:A) IN (s:A->bool) /\
                  (p2:A->B) (u:A) = (p2:A->B) (v:A)
                  ==> (u:A) = (v:A))) [18]
    proof
      let f be A->B;
      (!(u:A) (v:A).
           ((u:A) = (x:A) \/ (u:A) IN (s:A->bool)) /\
           ((v:A) = (x:A) \/ (v:A) IN (s:A->bool)) /\
           (f:A->B) (u:A) = (f:A->B) (v:A)
           ==> (u:A) = (v:A))
      ==> (!(x':A).
               ~((x':A) = (x:A) \/ (x':A) IN (s:A->bool))
               ==> (f:A->B) (x':A) = (@(y:B). (T:bool)))
      ==> (!(x':A).
               (x':A) = (x:A) \/ (x':A) IN (s:A->bool)
               ==> (f:A->B) (x':A) IN (t:B->bool))
      ==> (?(p1:B) (p2:A->B).
               (f:A->B) =
               (\(u:A).
                    if (u:A) = (x:A) then (p1:B) else (p2:A->B) (u:A)) /\
               (p1:B) IN (t:B->bool) /\
               (!(x:A).
                    (x:A) IN (s:A->bool)
                    ==> (p2:A->B) (x:A) IN (t:B->bool) /\
                        ~((p2:A->B) (x:A) = (p1:B))) /\
               (!(x:A).
                    ~((x:A) IN (s:A->bool))
                    ==> (p2:A->B) (x:A) = (@(y:B). (T:bool))) /\
               (!(u:A) (v:A).
                    (u:A) IN (s:A->bool) /\
                    (v:A) IN (s:A->bool) /\
                    (p2:A->B) (u:A) = (p2:A->B) (v:A)
                    ==> (u:A) = (v:A))) [19]
      proof
        assume !(u:A) (v:A).
                   ((u:A) = (x:A) \/ (u:A) IN (s:A->bool)) /\
                   ((v:A) = (x:A) \/ (v:A) IN (s:A->bool)) /\
                   (f:A->B) (u:A) = (f:A->B) (v:A)
                   ==> (u:A) = (v:A) [20];
        assume !(x':A).
                   ~((x':A) = (x:A) \/ (x':A) IN (s:A->bool))
                   ==> (f:A->B) (x':A) = (@(y:B). (T:bool)) [21];
        assume !(x':A).
                   (x':A) = (x:A) \/ (x':A) IN (s:A->bool)
                   ==> (f:A->B) (x':A) IN (t:B->bool) [22];
        (!(x':A).
             (f:A->B) (x':A) =
             (if (x':A) = (x:A)
              then (f:A->B) (x:A)
              else if (x':A) = (x:A)
                   then @(y:B). (T:bool)
                   else (f:A->B) (x':A))) /\
        (f:A->B) (x:A) IN (t:B->bool) /\
        (!(x':A).
             (x':A) IN (s:A->bool)
             ==> (if (x':A) = (x:A)
                  then @(y:B). (T:bool)
                  else (f:A->B) (x':A)) IN
                 (t:B->bool) /\
                 ~((if (x':A) = (x:A)
                    then @(y:B). (T:bool)
                    else (f:A->B) (x':A)) =
                   (f:A->B) (x:A))) /\
        (!(x':A).
             ~((x':A) IN (s:A->bool))
             ==> (if (x':A) = (x:A)
                  then @(y:B). (T:bool)
                  else (f:A->B) (x':A)) =
                 (@(y:B). (T:bool))) /\
        (!(u:A) (v:A).
             (u:A) IN (s:A->bool) /\
             (v:A) IN (s:A->bool) /\
             (if (u:A) = (x:A)
              then @(y:B). (T:bool)
              else (f:A->B) (u:A)) =
             (if (v:A) = (x:A)
              then @(y:B). (T:bool)
              else (f:A->B) (v:A))
             ==> (u:A) = (v:A)) [23]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,22,21,20;
        (f:A->B) =
        (\(u:A).
             if (u:A) = (x:A)
             then (f:A->B) (x:A)
             else (\(u:A).
                       if (u:A) = (x:A)
                       then @(y:B). (T:bool)
                       else (f:A->B) (u:A))
                  (u:A)) /\
        (f:A->B) (x:A) IN (t:B->bool) /\
        (!(x':A).
             (x':A) IN (s:A->bool)
             ==> (\(u:A).
                      if (u:A) = (x:A)
                      then @(y:B). (T:bool)
                      else (f:A->B) (u:A))
                 (x':A) IN
                 (t:B->bool) /\
                 ~((\(u:A).
                        if (u:A) = (x:A)
                        then @(y:B). (T:bool)
                        else (f:A->B) (u:A))
                   (x':A) =
                   (f:A->B) (x:A))) /\
        (!(x':A).
             ~((x':A) IN (s:A->bool))
             ==> (\(u:A).
                      if (u:A) = (x:A)
                      then @(y:B). (T:bool)
                      else (f:A->B) (u:A))
                 (x':A) =
                 (@(y:B). (T:bool))) /\
        (!(u:A) (v:A).
             (u:A) IN (s:A->bool) /\
             (v:A) IN (s:A->bool) /\
             (\(u:A).
                  if (u:A) = (x:A)
                  then @(y:B). (T:bool)
                  else (f:A->B) (u:A))
             (u:A) =
             (\(u:A).
                  if (u:A) = (x:A)
                  then @(y:B). (T:bool)
                  else (f:A->B) (u:A))
             (v:A)
             ==> (u:A) = (v:A)) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM]),17,16,15,14,13,22,21,20,23;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""] 1 (MAP_EVERY EXISTS_TAC
  [parse_term "(f:A->B) x";
  parse_term "\\u. if u = x then @y. T else (f:A->B) u"]),17,16,15,14,13,22,21,20,24;
      (!(x':A).
           (x':A) = (x:A) \/ (x':A) IN (s:A->bool)
           ==> (f:A->B) (x':A) IN (t:B->bool)) /\
      (!(x':A).
           ~((x':A) = (x:A) \/ (x':A) IN (s:A->bool))
           ==> (f:A->B) (x':A) = (@(y:B). (T:bool))) /\
      (!(u:A) (v:A).
           ((u:A) = (x:A) \/ (u:A) IN (s:A->bool)) /\
           ((v:A) = (x:A) \/ (v:A) IN (s:A->bool)) /\
           (f:A->B) (u:A) = (f:A->B) (v:A)
           ==> (u:A) = (v:A))
      ==> (?(p1:B) (p2:A->B).
               (f:A->B) =
               (\(u:A).
                    if (u:A) = (x:A) then (p1:B) else (p2:A->B) (u:A)) /\
               (p1:B) IN (t:B->bool) /\
               (!(x:A).
                    (x:A) IN (s:A->bool)
                    ==> (p2:A->B) (x:A) IN (t:B->bool) /\
                        ~((p2:A->B) (x:A) = (p1:B))) /\
               (!(x:A).
                    ~((x:A) IN (s:A->bool))
                    ==> (p2:A->B) (x:A) = (@(y:B). (T:bool))) /\
               (!(u:A) (v:A).
                    (u:A) IN (s:A->bool) /\
                    (v:A) IN (s:A->bool) /\
                    (p2:A->B) (u:A) = (p2:A->B) (v:A)
                    ==> (u:A) = (v:A))) [25]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),17,16,15,14,13,19;
      (!(x':A).
           (x':A) IN (x:A) INSERT (s:A->bool)
           ==> (f:A->B) (x':A) IN (t:B->bool)) /\
      (!(x':A).
           ~((x':A) IN (x:A) INSERT (s:A->bool))
           ==> (f:A->B) (x':A) = (@(y:B). (T:bool))) /\
      (!(u:A) (v:A).
           (u:A) IN (x:A) INSERT (s:A->bool) /\
           (v:A) IN (x:A) INSERT (s:A->bool) /\
           (f:A->B) (u:A) = (f:A->B) (v:A)
           ==> (u:A) = (v:A))
      ==> (?(p1:B) (p2:A->B).
               (f:A->B) =
               (\(u:A).
                    if (u:A) = (x:A) then (p1:B) else (p2:A->B) (u:A)) /\
               (p1:B) IN (t:B->bool) /\
               (!(x:A).
                    (x:A) IN (s:A->bool)
                    ==> (p2:A->B) (x:A) IN (t:B->bool) DELETE (p1:B)) /\
               (!(x:A).
                    ~((x:A) IN (s:A->bool))
                    ==> (p2:A->B) (x:A) = (@(y:B). (T:bool))) /\
               (!(u:A) (v:A).
                    (u:A) IN (s:A->bool) /\
                    (v:A) IN (s:A->bool) /\
                    (p2:A->B) (u:A) = (p2:A->B) (v:A)
                    ==> (u:A) = (v:A))) [26]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; IN_DELETE]),17,16,15,14,13,25;
      !(y:B) (g:A->B).
          (f:A->B) =
          (\(u:A). if (u:A) = (x:A) then (y:B) else (g:A->B) (u:A)) /\
          (y:B) IN (t:B->bool) /\
          (!(x:A).
               (x:A) IN (s:A->bool)
               ==> (g:A->B) (x:A) IN (t:B->bool) /\
                   ~((g:A->B) (x:A) = (y:B))) /\
          (!(x:A).
               ~((x:A) IN (s:A->bool))
               ==> (g:A->B) (x:A) = (@(y:B). (T:bool))) /\
          (!(u:A) (v:A).
               (u:A) IN (s:A->bool) /\
               (v:A) IN (s:A->bool) /\
               (g:A->B) (u:A) = (g:A->B) (v:A)
               ==> (u:A) = (v:A))
          ==> (!(x':A).
                   (x':A) = (x:A) \/ (x':A) IN (s:A->bool)
                   ==> (f:A->B) (x':A) IN (t:B->bool)) /\
              (!(x':A).
                   ~((x':A) = (x:A) \/ (x':A) IN (s:A->bool))
                   ==> (f:A->B) (x':A) = (@(y:B). (T:bool))) /\
              (!(u:A) (v:A).
                   ((u:A) = (x:A) \/ (u:A) IN (s:A->bool)) /\
                   ((v:A) = (x:A) \/ (v:A) IN (s:A->bool)) /\
                   (f:A->B) (u:A) = (f:A->B) (v:A)
                   ==> (u:A) = (v:A)) [27]
      proof
        let y be B;
        let g be A->B;
        (!(u:A) (v:A).
             (u:A) IN (s:A->bool) /\
             (v:A) IN (s:A->bool) /\
             (g:A->B) (u:A) = (g:A->B) (v:A)
             ==> (u:A) = (v:A))
        ==> (!(x:A).
                 ~((x:A) IN (s:A->bool))
                 ==> (g:A->B) (x:A) = (@(y:B). (T:bool)))
        ==> (!(x:A).
                 (x:A) IN (s:A->bool)
                 ==> (g:A->B) (x:A) IN (t:B->bool) /\
                     ~((g:A->B) (x:A) = (y:B)))
        ==> (y:B) IN (t:B->bool)
        ==> (f:A->B) =
            (\(u:A). if (u:A) = (x:A) then (y:B) else (g:A->B) (u:A))
        ==> (!(x':A).
                 (x':A) = (x:A) \/ (x':A) IN (s:A->bool)
                 ==> (f:A->B) (x':A) IN (t:B->bool)) /\
            (!(x':A).
                 ~((x':A) = (x:A) \/ (x':A) IN (s:A->bool))
                 ==> (f:A->B) (x':A) = (@(y:B). (T:bool))) /\
            (!(u:A) (v:A).
                 ((u:A) = (x:A) \/ (u:A) IN (s:A->bool)) /\
                 ((v:A) = (x:A) \/ (v:A) IN (s:A->bool)) /\
                 (f:A->B) (u:A) = (f:A->B) (v:A)
                 ==> (u:A) = (v:A)) [28]
        proof
          assume !(u:A) (v:A).
                     (u:A) IN (s:A->bool) /\
                     (v:A) IN (s:A->bool) /\
                     (g:A->B) (u:A) = (g:A->B) (v:A)
                     ==> (u:A) = (v:A) [29];
          assume !(x:A).
                     ~((x:A) IN (s:A->bool))
                     ==> (g:A->B) (x:A) = (@(y:B). (T:bool)) [30];
          assume !(x:A).
                     (x:A) IN (s:A->bool)
                     ==> (g:A->B) (x:A) IN (t:B->bool) /\
                         ~((g:A->B) (x:A) = (y:B)) [31];
          assume (y:B) IN (t:B->bool) [32];
          assume (f:A->B) =
                 (\(u:A).
                      if (u:A) = (x:A) then (y:B) else (g:A->B) (u:A)) [33];
          (!(x':A).
               (x':A) = (x:A) \/ (x':A) IN (s:A->bool)
               ==> (\(u:A).
                        if (u:A) = (x:A) then (y:B) else (g:A->B) (u:A))
                   (x':A) IN
                   (t:B->bool)) /\
          (!(x':A).
               ~((x':A) = (x:A) \/ (x':A) IN (s:A->bool))
               ==> (\(u:A).
                        if (u:A) = (x:A) then (y:B) else (g:A->B) (u:A))
                   (x':A) =
                   (@(y:B). (T:bool))) /\
          (!(u:A) (v:A).
               ((u:A) = (x:A) \/ (u:A) IN (s:A->bool)) /\
               ((v:A) = (x:A) \/ (v:A) IN (s:A->bool)) /\
               (\(u:A).
                    if (u:A) = (x:A) then (y:B) else (g:A->B) (u:A))
               (u:A) =
               (\(u:A).
                    if (u:A) = (x:A) then (y:B) else (g:A->B) (u:A))
               (v:A)
               ==> (u:A) = (v:A)) [34]
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,32,31,30,29;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM SUBST_ALL_TAC),17,16,15,14,13,33,32,31,30,29,34;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),17,16,15,14,13,28;
      !(p1:B) (p2:A->B).
          (f:A->B) =
          (\(u:A). if (u:A) = (x:A) then (p1:B) else (p2:A->B) (u:A)) /\
          (p1:B) IN (t:B->bool) /\
          (!(x:A).
               (x:A) IN (s:A->bool)
               ==> (p2:A->B) (x:A) IN (t:B->bool) /\
                   ~((p2:A->B) (x:A) = (p1:B))) /\
          (!(x:A).
               ~((x:A) IN (s:A->bool))
               ==> (p2:A->B) (x:A) = (@(y:B). (T:bool))) /\
          (!(u:A) (v:A).
               (u:A) IN (s:A->bool) /\
               (v:A) IN (s:A->bool) /\
               (p2:A->B) (u:A) = (p2:A->B) (v:A)
               ==> (u:A) = (v:A))
          ==> (!(x':A).
                   (x':A) = (x:A) \/ (x':A) IN (s:A->bool)
                   ==> (f:A->B) (x':A) IN (t:B->bool)) /\
              (!(x':A).
                   ~((x':A) = (x:A) \/ (x':A) IN (s:A->bool))
                   ==> (f:A->B) (x':A) = (@(y:B). (T:bool))) /\
              (!(u:A) (v:A).
                   ((u:A) = (x:A) \/ (u:A) IN (s:A->bool)) /\
                   ((v:A) = (x:A) \/ (v:A) IN (s:A->bool)) /\
                   (f:A->B) (u:A) = (f:A->B) (v:A)
                   ==> (u:A) = (v:A)) [35]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MAP_EVERY X_GEN_TAC [parse_term "y:B"; parse_term "g:A->B"]),17,16,15,14,13,27;
      (?(p1:B) (p2:A->B).
           (f:A->B) =
           (\(u:A). if (u:A) = (x:A) then (p1:B) else (p2:A->B) (u:A)) /\
           (p1:B) IN (t:B->bool) /\
           (!(x:A).
                (x:A) IN (s:A->bool)
                ==> (p2:A->B) (x:A) IN (t:B->bool) DELETE (p1:B)) /\
           (!(x:A).
                ~((x:A) IN (s:A->bool))
                ==> (p2:A->B) (x:A) = (@(y:B). (T:bool))) /\
           (!(u:A) (v:A).
                (u:A) IN (s:A->bool) /\
                (v:A) IN (s:A->bool) /\
                (p2:A->B) (u:A) = (p2:A->B) (v:A)
                ==> (u:A) = (v:A)))
      ==> (!(x':A).
               (x':A) IN (x:A) INSERT (s:A->bool)
               ==> (f:A->B) (x':A) IN (t:B->bool)) /\
          (!(x':A).
               ~((x':A) IN (x:A) INSERT (s:A->bool))
               ==> (f:A->B) (x':A) = (@(y:B). (T:bool))) /\
          (!(u:A) (v:A).
               (u:A) IN (x:A) INSERT (s:A->bool) /\
               (v:A) IN (x:A) INSERT (s:A->bool) /\
               (f:A->B) (u:A) = (f:A->B) (v:A)
               ==> (u:A) = (v:A)) [36]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [IN_INSERT; IN_DELETE; LEFT_IMP_EXISTS_THM]),17,16,15,14,13,35;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (EQ_TAC),17,16,15,14,13,26,36;
    !(x':A->B).
        ((!(x'':A).
              (x'':A) IN (x:A) INSERT (s:A->bool)
              ==> (x':A->B) (x'':A) IN (t:B->bool)) /\
         (!(x'':A).
              ~((x'':A) IN (x:A) INSERT (s:A->bool))
              ==> (x':A->B) (x'':A) = (@(y:B). (T:bool))) /\
         (!(u:A) (v:A).
              (u:A) IN (x:A) INSERT (s:A->bool) /\
              (v:A) IN (x:A) INSERT (s:A->bool) /\
              (x':A->B) (u:A) = (x':A->B) (v:A)
              ==> (u:A) = (v:A))) =
        (?(p1:B) (p2:A->B).
             (x':A->B) =
             (\(u:A).
                  if (u:A) = (x:A) then (p1:B) else (p2:A->B) (u:A)) /\
             (p1:B) IN (t:B->bool) /\
             (!(x:A).
                  (x:A) IN (s:A->bool)
                  ==> (p2:A->B) (x:A) IN (t:B->bool) DELETE (p1:B)) /\
             (!(x:A).
                  ~((x:A) IN (s:A->bool))
                  ==> (p2:A->B) (x:A) = (@(y:B). (T:bool))) /\
             (!(u:A) (v:A).
                  (u:A) IN (s:A->bool) /\
                  (v:A) IN (s:A->bool) /\
                  (p2:A->B) (u:A) = (p2:A->B) (v:A)
                  ==> (u:A) = (v:A))) [37]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "f:A->B")),17,16,15,14,13,18;
    !(x':A->B).
        ((!(x'':A).
              (x'':A) IN (x:A) INSERT (s:A->bool)
              ==> (x':A->B) (x'':A) IN (t:B->bool)) /\
         (!(x'':A).
              ~((x'':A) IN (x:A) INSERT (s:A->bool))
              ==> (x':A->B) (x'':A) = (@(y:B). (T:bool))) /\
         (!(u:A) (v:A).
              (u:A) IN (x:A) INSERT (s:A->bool) /\
              (v:A) IN (x:A) INSERT (s:A->bool) /\
              (x':A->B) (u:A) = (x':A->B) (v:A)
              ==> (u:A) = (v:A))) =
        (?(p1:B) (p2:A->B).
             (x':A->B) =
             (\(u:A).
                  if (u:A) = (x:A) then (p1:B) else (p2:A->B) (u:A)) /\
             (?(y:B) (g:A->B).
                  (p1:B) = (y:B) /\
                  (p2:A->B) = (g:A->B) /\
                  (y:B) IN (t:B->bool) /\
                  (!(x:A).
                       (x:A) IN (s:A->bool)
                       ==> (g:A->B) (x:A) IN (t:B->bool) DELETE (y:B)) /\
                  (!(x:A).
                       ~((x:A) IN (s:A->bool))
                       ==> (g:A->B) (x:A) = (@(y:B). (T:bool))) /\
                  (!(u:A) (v:A).
                       (u:A) IN (s:A->bool) /\
                       (v:A) IN (s:A->bool) /\
                       (g:A->B) (u:A) = (g:A->B) (v:A)
                       ==> (u:A) = (v:A)))) [38]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; UNWIND_THM1]),17,16,15,14,13,37;
    !(x':A->B).
        (((!(x'':A).
               (x'':A) IN (x:A) INSERT (s:A->bool)
               ==> (x':A->B) (x'':A) IN (t:B->bool)) /\
          (!(x'':A).
               ~((x'':A) IN (x:A) INSERT (s:A->bool))
               ==> (x':A->B) (x'':A) = (@(y:B). (T:bool)))) /\
         (!(u:A) (v:A).
              (u:A) IN (x:A) INSERT (s:A->bool) /\
              (v:A) IN (x:A) INSERT (s:A->bool) /\
              (x':A->B) (u:A) = (x':A->B) (v:A)
              ==> (u:A) = (v:A))) =
        (?(x'':B#(A->B)).
             (x':A->B) =
             (\((y:B),(g:A->B)) (u:A).
                  if (u:A) = (x:A) then (y:B) else (g:A->B) (u:A))
             (x'':B#(A->B)) /\
             (?(y:B) (g:A->B).
                  (x'':B#(A->B)) = (y:B),(g:A->B) /\
                  (y:B) IN (t:B->bool) /\
                  ((!(x:A).
                        (x:A) IN (s:A->bool)
                        ==> (g:A->B) (x:A) IN (t:B->bool) DELETE (y:B)) /\
                   (!(x:A).
                        ~((x:A) IN (s:A->bool))
                        ==> (g:A->B) (x:A) = (@(y:B). (T:bool)))) /\
                  (!(u:A) (v:A).
                       (u:A) IN (s:A->bool) /\
                       (v:A) IN (s:A->bool) /\
                       (g:A->B) (u:A) = (g:A->B) (v:A)
                       ==> (u:A) = (v:A)))) [39]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ; EXISTS_PAIR_THM; GSYM CONJ_ASSOC]),17,16,15,14,13,38;
    !(x':A->B).
        (((!(x'':A).
               (x'':A) IN (x:A) INSERT (s:A->bool)
               ==> (x':A->B) (x'':A) IN (t:B->bool)) /\
          (!(x'':A).
               ~((x'':A) IN (x:A) INSERT (s:A->bool))
               ==> (x':A->B) (x'':A) = (@(y:B). (T:bool)))) /\
         (!(u:A) (v:A).
              (u:A) IN (x:A) INSERT (s:A->bool) /\
              (v:A) IN (x:A) INSERT (s:A->bool) /\
              (x':A->B) (u:A) = (x':A->B) (v:A)
              ==> (u:A) = (v:A))) =
        (?(x'':B#(A->B)).
             (x':A->B) =
             (\((y:B),(g:A->B)) (u:A).
                  if (u:A) = (x:A) then (y:B) else (g:A->B) (u:A))
             (x'':B#(A->B)) /\
             (?(y:B) (g:A->B).
                  ((y:B) IN (t:B->bool) /\
                   ((!(x:A).
                         (x:A) IN (s:A->bool)
                         ==> (g:A->B) (x:A) IN (t:B->bool) DELETE (y:B)) /\
                    (!(x:A).
                         ~((x:A) IN (s:A->bool))
                         ==> (g:A->B) (x:A) = (@(y:B). (T:bool)))) /\
                   (!(u:A) (v:A).
                        (u:A) IN (s:A->bool) /\
                        (v:A) IN (s:A->bool) /\
                        (g:A->B) (u:A) = (g:A->B) (v:A)
                        ==> (u:A) = (v:A))) /\
                  (x'':B#(A->B)) = (y:B),(g:A->B))) [40]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC
  [TAUT (parse_term "(a /\\ b /\\ c) /\\ d <=> d /\\ a /\\ b /\\ c")]),17,16,15,14,13,39;
    {(f:A->B) | (f:A->B) IN (x:A) INSERT (s:A->bool) --> (t:B->bool) /\
                (!(u:A) (v:A).
                     (u:A) IN (x:A) INSERT (s:A->bool) /\
                     (v:A) IN (x:A) INSERT (s:A->bool) /\
                     (f:A->B) (u:A) = (f:A->B) (v:A)
                     ==> (u:A) = (v:A))} =
    (IMAGE:(B#(A->B)->A->B)->(B#(A->B)->bool)->(A->B)->bool)
    (\((y:B),(g:A->B)) (u:A).
         if (u:A) = (x:A) then (y:B) else (g:A->B) (u:A))
    {(y:B),(g:A->B) | (y:B) IN (t:B->bool) /\
                      (g:A->B) IN
                      {(f:A->B) | (f:A->B) IN
                                  (s:A->bool) -->
                                  (t:B->bool) DELETE (y:B) /\
                                  (!(u:A) (v:A).
                                       (u:A) IN (s:A->bool) /\
                                       (v:A) IN (s:A->bool) /\
                                       (f:A->B) (u:A) = (f:A->B) (v:A)
                                       ==> (u:A) = (v:A))}} [41]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [EXTENSION; IN_IMAGE; funspace; IN_ELIM_THM]),17,16,15,14,13,40;
    !(p1:B) (p1':B) (p2:A->B) (p2':A->B).
        ((p1:B) IN (t:B->bool) /\
         ((!(x:A).
               (x:A) IN (s:A->bool)
               ==> (p2:A->B) (x:A) IN (t:B->bool) /\
                   ~((p2:A->B) (x:A) = (p1:B))) /\
          (!(x:A).
               ~((x:A) IN (s:A->bool))
               ==> (p2:A->B) (x:A) = (@(y:B). (T:bool)))) /\
         (!(u:A) (v:A).
              (u:A) IN (s:A->bool) /\
              (v:A) IN (s:A->bool) /\
              (p2:A->B) (u:A) = (p2:A->B) (v:A)
              ==> (u:A) = (v:A))) /\
        ((p1':B) IN (t:B->bool) /\
         ((!(x:A).
               (x:A) IN (s:A->bool)
               ==> (p2':A->B) (x:A) IN (t:B->bool) /\
                   ~((p2':A->B) (x:A) = (p1':B))) /\
          (!(x:A).
               ~((x:A) IN (s:A->bool))
               ==> (p2':A->B) (x:A) = (@(y:B). (T:bool)))) /\
         (!(u:A) (v:A).
              (u:A) IN (s:A->bool) /\
              (v:A) IN (s:A->bool) /\
              (p2':A->B) (u:A) = (p2':A->B) (v:A)
              ==> (u:A) = (v:A))) /\
        (!(x':A).
             (if (x':A) = (x:A) then (p1:B) else (p2:A->B) (x':A)) =
             (if (x':A) = (x:A) then (p1':B) else (p2':A->B) (x':A)))
        ==> (p1:B) = (p1':B) /\
            (!(x:A). (p2:A->B) (x:A) = (p2':A->B) (x:A)) [42]
    proof
      let p1 p1' be B;
      let p2 p2' be A->B;
      (!(x':A).
           (if (x':A) = (x:A) then (p1:B) else (p2:A->B) (x':A)) =
           (if (x':A) = (x:A) then (p1':B) else (p2':A->B) (x':A)))
      ==> (!(u:A) (v:A).
               (u:A) IN (s:A->bool) /\
               (v:A) IN (s:A->bool) /\
               (p2':A->B) (u:A) = (p2':A->B) (v:A)
               ==> (u:A) = (v:A))
      ==> (!(x:A).
               ~((x:A) IN (s:A->bool))
               ==> (p2':A->B) (x:A) = (@(y:B). (T:bool)))
      ==> (!(x:A).
               (x:A) IN (s:A->bool)
               ==> (p2':A->B) (x:A) IN (t:B->bool) /\
                   ~((p2':A->B) (x:A) = (p1':B)))
      ==> (p1':B) IN (t:B->bool)
      ==> (!(u:A) (v:A).
               (u:A) IN (s:A->bool) /\
               (v:A) IN (s:A->bool) /\
               (p2:A->B) (u:A) = (p2:A->B) (v:A)
               ==> (u:A) = (v:A))
      ==> (!(x:A).
               ~((x:A) IN (s:A->bool))
               ==> (p2:A->B) (x:A) = (@(y:B). (T:bool)))
      ==> (!(x:A).
               (x:A) IN (s:A->bool)
               ==> (p2:A->B) (x:A) IN (t:B->bool) /\
                   ~((p2:A->B) (x:A) = (p1:B)))
      ==> (p1:B) IN (t:B->bool)
      ==> (p1:B) = (p1':B) /\
          (!(x:A). (p2:A->B) (x:A) = (p2':A->B) (x:A)) [43]
      proof
        assume !(x':A).
                   (if (x':A) = (x:A) then (p1:B) else (p2:A->B) (x':A)) =
                   (if (x':A) = (x:A)
                    then (p1':B)
                    else (p2':A->B) (x':A)) [44];
        assume !(u:A) (v:A).
                   (u:A) IN (s:A->bool) /\
                   (v:A) IN (s:A->bool) /\
                   (p2':A->B) (u:A) = (p2':A->B) (v:A)
                   ==> (u:A) = (v:A) [45];
        assume !(x:A).
                   ~((x:A) IN (s:A->bool))
                   ==> (p2':A->B) (x:A) = (@(y:B). (T:bool)) [46];
        assume !(x:A).
                   (x:A) IN (s:A->bool)
                   ==> (p2':A->B) (x:A) IN (t:B->bool) /\
                       ~((p2':A->B) (x:A) = (p1':B)) [47];
        assume (p1':B) IN (t:B->bool) [48];
        assume !(u:A) (v:A).
                   (u:A) IN (s:A->bool) /\
                   (v:A) IN (s:A->bool) /\
                   (p2:A->B) (u:A) = (p2:A->B) (v:A)
                   ==> (u:A) = (v:A) [49];
        assume !(x:A).
                   ~((x:A) IN (s:A->bool))
                   ==> (p2:A->B) (x:A) = (@(y:B). (T:bool)) [50];
        assume !(x:A).
                   (x:A) IN (s:A->bool)
                   ==> (p2:A->B) (x:A) IN (t:B->bool) /\
                       ~((p2:A->B) (x:A) = (p1:B)) [51];
        assume (p1:B) IN (t:B->bool) [52];
        (p1:B) = (p1':B) [53]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_INSERT]),17,16,15,14,13,52,51,50,49,48,47,46,45,44;
        !(u:A). (p2:A->B) (u:A) = (p2':A->B) (u:A) [54]
        proof
          let u be A;
          (u:A) = (x:A) ==> (p2:A->B) (u:A) = (p2':A->B) (u:A) [55]
          proof
            assume (u:A) = (x:A) [56];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,52,51,50,49,48,47,46,45,44,56;
          ~((u:A) = (x:A)) ==> (p2:A->B) (u:A) = (p2':A->B) (u:A) [57]
          proof
            assume ~((u:A) = (x:A)) [58];
          qed
            by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC []),17,16,15,14,13,52,51,50,49,48,47,46,45,44,58;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "u:A = x")),17,16,15,14,13,52,51,50,49,48,47,46,45,44,55,57;
        !(x:A). (p2:A->B) (x:A) = (p2':A->B) (x:A) [59]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 1 (X_GEN_TAC (parse_term "u:A")),17,16,15,14,13,52,51,50,49,48,47,46,45,44,54;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""; ""] 2 (CONJ_TAC),17,16,15,14,13,52,51,50,49,48,47,46,45,44,53,59;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (STRIP_TAC),17,16,15,14,13,43;
    !(p1:B) (p2:A->B) (p1':B) (p2':A->B).
        ((p1:B) IN (t:B->bool) /\
         ((!(x:A).
               (x:A) IN (s:A->bool)
               ==> (p2:A->B) (x:A) IN (t:B->bool) /\
                   ~((p2:A->B) (x:A) = (p1:B))) /\
          (!(x:A).
               ~((x:A) IN (s:A->bool))
               ==> (p2:A->B) (x:A) = (@(y:B). (T:bool)))) /\
         (!(u:A) (v:A).
              (u:A) IN (s:A->bool) /\
              (v:A) IN (s:A->bool) /\
              (p2:A->B) (u:A) = (p2:A->B) (v:A)
              ==> (u:A) = (v:A))) /\
        ((p1':B) IN (t:B->bool) /\
         ((!(x:A).
               (x:A) IN (s:A->bool)
               ==> (p2':A->B) (x:A) IN (t:B->bool) /\
                   ~((p2':A->B) (x:A) = (p1':B))) /\
          (!(x:A).
               ~((x:A) IN (s:A->bool))
               ==> (p2':A->B) (x:A) = (@(y:B). (T:bool)))) /\
         (!(u:A) (v:A).
              (u:A) IN (s:A->bool) /\
              (v:A) IN (s:A->bool) /\
              (p2':A->B) (u:A) = (p2':A->B) (v:A)
              ==> (u:A) = (v:A))) /\
        (!(x':A).
             (if (x':A) = (x:A) then (p1:B) else (p2:A->B) (x':A)) =
             (if (x':A) = (x:A) then (p1':B) else (p2':A->B) (x':A)))
        ==> (p1:B) = (p1':B) /\
            (!(x:A). (p2:A->B) (x:A) = (p2':A->B) (x:A)) [60]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REPEAT GEN_TAC),17,16,15,14,13,42;
    !(p1:B) (p2:A->B) (p1':B) (p2':A->B).
        ((p1:B) IN (t:B->bool) /\
         (p2:A->B) IN (s:A->bool) --> (t:B->bool) DELETE (p1:B) /\
         (!(u:A) (v:A).
              (u:A) IN (s:A->bool) /\
              (v:A) IN (s:A->bool) /\
              (p2:A->B) (u:A) = (p2:A->B) (v:A)
              ==> (u:A) = (v:A))) /\
        ((p1':B) IN (t:B->bool) /\
         (p2':A->B) IN (s:A->bool) --> (t:B->bool) DELETE (p1':B) /\
         (!(u:A) (v:A).
              (u:A) IN (s:A->bool) /\
              (v:A) IN (s:A->bool) /\
              (p2':A->B) (u:A) = (p2':A->B) (v:A)
              ==> (u:A) = (v:A))) /\
        (\(u:A). if (u:A) = (x:A) then (p1:B) else (p2:A->B) (u:A)) =
        (\(u:A). if (u:A) = (x:A) then (p1':B) else (p2':A->B) (u:A))
        ==> (p1:B) = (p1':B) /\ (p2:A->B) = (p2':A->B) [61]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM; funspace; IN_ELIM_THM; IN_INSERT; IN_DELETE]),17,16,15,14,13,60;
    !(p1:B) (p2:A->B) (p1':B) (p2':A->B).
        (?(y:B) (g:A->B).
             (p1:B) = (y:B) /\
             (p2:A->B) = (g:A->B) /\
             (y:B) IN (t:B->bool) /\
             (g:A->B) IN (s:A->bool) --> (t:B->bool) DELETE (y:B) /\
             (!(u:A) (v:A).
                  (u:A) IN (s:A->bool) /\
                  (v:A) IN (s:A->bool) /\
                  (g:A->B) (u:A) = (g:A->B) (v:A)
                  ==> (u:A) = (v:A))) /\
        (?(y:B) (g:A->B).
             (p1':B) = (y:B) /\
             (p2':A->B) = (g:A->B) /\
             (y:B) IN (t:B->bool) /\
             (g:A->B) IN (s:A->bool) --> (t:B->bool) DELETE (y:B) /\
             (!(u:A) (v:A).
                  (u:A) IN (s:A->bool) /\
                  (v:A) IN (s:A->bool) /\
                  (g:A->B) (u:A) = (g:A->B) (v:A)
                  ==> (u:A) = (v:A))) /\
        (\(u:A). if (u:A) = (x:A) then (p1:B) else (p2:A->B) (u:A)) =
        (\(u:A). if (u:A) = (x:A) then (p1':B) else (p2':A->B) (u:A))
        ==> (p1:B) = (p1':B) /\ (p2:A->B) = (p2':A->B) [62]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [RIGHT_EXISTS_AND_THM; UNWIND_THM1]),17,16,15,14,13,61;
    !(p1:B) (p2:A->B) (p1':B) (p2':A->B).
        (?(y:B) (g:A->B).
             (p1:B),(p2:A->B) = (y:B),(g:A->B) /\
             (y:B) IN (t:B->bool) /\
             (g:A->B) IN (s:A->bool) --> (t:B->bool) DELETE (y:B) /\
             (!(u:A) (v:A).
                  (u:A) IN (s:A->bool) /\
                  (v:A) IN (s:A->bool) /\
                  (g:A->B) (u:A) = (g:A->B) (v:A)
                  ==> (u:A) = (v:A))) /\
        (?(y:B) (g:A->B).
             (p1':B),(p2':A->B) = (y:B),(g:A->B) /\
             (y:B) IN (t:B->bool) /\
             (g:A->B) IN (s:A->bool) --> (t:B->bool) DELETE (y:B) /\
             (!(u:A) (v:A).
                  (u:A) IN (s:A->bool) /\
                  (v:A) IN (s:A->bool) /\
                  (g:A->B) (u:A) = (g:A->B) (v:A)
                  ==> (u:A) = (v:A))) /\
        (\(u:A). if (u:A) = (x:A) then (p1:B) else (p2:A->B) (u:A)) =
        (\(u:A). if (u:A) = (x:A) then (p1':B) else (p2':A->B) (u:A))
        ==> (p1:B),(p2:A->B) = (p1':B),(p2':A->B) [63]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [PAIR_EQ; EXISTS_PAIR_THM; GSYM CONJ_ASSOC]),17,16,15,14,13,62;
    !(p1:B) (p2:A->B) (p1':B) (p2':A->B).
        (?(y:B) (g:A->B).
             ((y:B) IN (t:B->bool) /\
              (g:A->B) IN (s:A->bool) --> (t:B->bool) DELETE (y:B) /\
              (!(u:A) (v:A).
                   (u:A) IN (s:A->bool) /\
                   (v:A) IN (s:A->bool) /\
                   (g:A->B) (u:A) = (g:A->B) (v:A)
                   ==> (u:A) = (v:A))) /\
             (p1:B),(p2:A->B) = (y:B),(g:A->B)) /\
        (?(y:B) (g:A->B).
             ((y:B) IN (t:B->bool) /\
              (g:A->B) IN (s:A->bool) --> (t:B->bool) DELETE (y:B) /\
              (!(u:A) (v:A).
                   (u:A) IN (s:A->bool) /\
                   (v:A) IN (s:A->bool) /\
                   (g:A->B) (u:A) = (g:A->B) (v:A)
                   ==> (u:A) = (v:A))) /\
             (p1':B),(p2':A->B) = (y:B),(g:A->B)) /\
        (\(u:A). if (u:A) = (x:A) then (p1:B) else (p2:A->B) (u:A)) =
        (\(u:A). if (u:A) = (x:A) then (p1':B) else (p2':A->B) (u:A))
        ==> (p1:B),(p2:A->B) = (p1':B),(p2':A->B) [64]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ONCE_REWRITE_TAC [TAUT (parse_term "(a /\\ b) /\\ d <=> d /\\ a /\\ b")]),17,16,15,14,13,63;
    (((!) :(B#(A->B)->bool)->bool)
    (\(x' :B#(A->B)).
    (((!) :(B#(A->B)->bool)->bool)
     (\(y :B#(A->B)).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((IN) :B#(A->B)->(B#(A->B)->bool)->bool) (x' :B#(A->B)))
           ((GSPEC :(B#(A->B)->bool)->B#(A->B)->bool)
            (\(v :B#(A->B)).
             (((?) :(B->bool)->bool)
              (\(y :B).
               (((?) :((A->B)->bool)->bool)
                (\(g :A->B).
                 ((((SETSPEC :B#(A->B)->bool->B#(A->B)->bool)
                    (v :B#(A->B)))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :B->(B->bool)->bool) (y :B)) (t :B->bool)))
                    ((((IN) :(A->B)->((A->B)->bool)->bool) (g :A->B))
                     ((GSPEC :((A->B)->bool)->(A->B)->bool)
                      (\(v :A->B).
                       (((?) :((A->B)->bool)->bool)
                        (\(f :A->B).
                         ((((SETSPEC :(A->B)->bool->(A->B)->bool)
                            (v :A->B))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :(A->B)->((A->B)->bool)->bool)
                               (f :A->B))
                              ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                                (s :A->bool))
                               ((((DELETE) :(B->bool)->B->B->bool)
                                 (t :B->bool)) (y :B)))))
                            (((!) :(A->bool)->bool)
                             (\(u :A).
                              (((!) :(A->bool)->bool)
                               (\(v :A).
                                ((((==>) :bool->bool->bool)
                                  ((((/\) :bool->bool->bool)
                                    ((((IN) :A->(A->bool)->bool)
                                      (u :A)) (s :A->bool)))
                                   ((((/\) :bool->bool->bool)
                                     ((((IN) :A->(A->bool)->bool)
                                       (v :A)) (s :A->bool)))
                                    ((((=) :B->B->bool)
                                      ((f :A->B) (u :A)))
                                     ((f :A->B) (v :A))))))
                                 ((((=) :A->A->bool) (u :A)) (v :A)))))))))
                          (f :A->B)))))))))
                  ((((,) :B->(A->B)->B#(A->B)) (y :B)) (g :A->B)))))))))))
         ((((/\) :bool->bool->bool)
           ((((IN) :B#(A->B)->(B#(A->B)->bool)->bool) (y :B#(A->B)))
            ((GSPEC :(B#(A->B)->bool)->B#(A->B)->bool)
             (\(v :B#(A->B)).
              (((?) :(B->bool)->bool)
               (\(y :B).
                (((?) :((A->B)->bool)->bool)
                 (\(g :A->B).
                  ((((SETSPEC :B#(A->B)->bool->B#(A->B)->bool)
                     (v :B#(A->B)))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :B->(B->bool)->bool) (y :B))
                       (t :B->bool)))
                     ((((IN) :(A->B)->((A->B)->bool)->bool) (g :A->B))
                      ((GSPEC :((A->B)->bool)->(A->B)->bool)
                       (\(v :A->B).
                        (((?) :((A->B)->bool)->bool)
                         (\(f :A->B).
                          ((((SETSPEC :(A->B)->bool->(A->B)->bool)
                             (v :A->B))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :(A->B)->((A->B)->bool)->bool)
                                (f :A->B))
                               ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                                 (s :A->bool))
                                ((((DELETE) :(B->bool)->B->B->bool)
                                  (t :B->bool)) (y :B)))))
                             (((!) :(A->bool)->bool)
                              (\(u :A).
                               (((!) :(A->bool)->bool)
                                (\(v :A).
                                 ((((==>) :bool->bool->bool)
                                   ((((/\) :bool->bool->bool)
                                     ((((IN) :A->(A->bool)->bool)
                                       (u :A)) (s :A->bool)))
                                    ((((/\) :bool->bool->bool)
                                      ((((IN) :A->(A->bool)->bool)
                                        (v :A)) (s :A->bool)))
                                     ((((=) :B->B->bool)
                                       ((f :A->B) (u :A)))
                                      ((f :A->B) (v :A))))))
                                  ((((=) :A->A->bool) (u :A)) (v :A)))))))))
                           (f :A->B)))))))))
                   ((((,) :B->(A->B)->B#(A->B)) (y :B)) (g :A->B)))))))))))
          ((((=) :(A->B)->(A->B)->bool)
            (((GABS :((B#(A->B)->A->B)->bool)->B#(A->B)->A->B)
              (\(f :B#(A->B)->A->B).
               (((!) :(B->bool)->bool)
                (\(y :B).
                 (((!) :((A->B)->bool)->bool)
                  (\(g :A->B).
                   (((GEQ :(A->B)->(A->B)->bool)
                     ((f :B#(A->B)->A->B)
                      ((((,) :B->(A->B)->B#(A->B)) (y :B)) (g :A->B))))
                    (\(u :A).
                     ((((COND :bool->B->B->B)
                        ((((=) :A->A->bool) (u :A)) (x :A))) (y :B))
                      ((g :A->B) (u :A))))))))))) (x' :B#(A->B))))
           (((GABS :((B#(A->B)->A->B)->bool)->B#(A->B)->A->B)
             (\(f :B#(A->B)->A->B).
              (((!) :(B->bool)->bool)
               (\(y :B).
                (((!) :((A->B)->bool)->bool)
                 (\(g :A->B).
                  (((GEQ :(A->B)->(A->B)->bool)
                    ((f :B#(A->B)->A->B)
                     ((((,) :B->(A->B)->B#(A->B)) (y :B)) (g :A->B))))
                   (\(u :A).
                    ((((COND :bool->B->B->B)
                       ((((=) :A->A->bool) (u :A)) (x :A))) (y :B))
                     ((g :A->B) (u :A))))))))))) (y :B#(A->B)))))))
       ((((=) :B#(A->B)->B#(A->B)->bool) (x' :B#(A->B))) (y :B#(A->B)))))))) [65]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [FORALL_PAIR_THM; IN_ELIM_THM]),17,16,15,14,13,64;
    (n:num) = 0
    ==> (if (n:num) <
            (SUC:num->num) ((CARD:(A->bool)->num) (s:A->bool))
         then 0
         else (FACT:num->num) (n:num) DIV
              (FACT:num->num)
              ((n:num) -
               (SUC:num->num) ((CARD:(A->bool)->num) (s:A->bool)))) =
        (n:num) *
        (if (n:num) - 1 < (CARD:(A->bool)->num) (s:A->bool)
         then 0
         else (FACT:num->num) ((n:num) - 1) DIV
              (FACT:num->num)
              ((n:num) - 1 - (CARD:(A->bool)->num) (s:A->bool))) [66]
    proof
      assume (n:num) = 0 [67];
    qed
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES; LT_0]),17,16,15,13,67;
    ~((n:num) = 0)
    ==> (if (n:num) <
            (SUC:num->num) ((CARD:(A->bool)->num) (s:A->bool))
         then 0
         else (FACT:num->num) (n:num) DIV
              (FACT:num->num)
              ((n:num) -
               (SUC:num->num) ((CARD:(A->bool)->num) (s:A->bool)))) =
        (n:num) *
        (if (n:num) - 1 < (CARD:(A->bool)->num) (s:A->bool)
         then 0
         else (FACT:num->num) ((n:num) - 1) DIV
              (FACT:num->num)
              ((n:num) - 1 - (CARD:(A->bool)->num) (s:A->bool))) [68]
    proof
      assume ~((n:num) = 0) [69];
      (n:num) < (SUC:num->num) ((CARD:(A->bool)->num) (s:A->bool))
      ==> 0 =
          (n:num) *
          (if (T:bool)
           then 0
           else (FACT:num->num) ((n:num) - 1) DIV
                (FACT:num->num)
                ((n:num) - 1 - (CARD:(A->bool)->num) (s:A->bool))) [70]
      proof
        assume (n:num) <
               (SUC:num->num) ((CARD:(A->bool)->num) (s:A->bool)) [71];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [MULT_CLAUSES]),17,16,15,13,69,71;
      ~((n:num) < (SUC:num->num) ((CARD:(A->bool)->num) (s:A->bool)))
      ==> (FACT:num->num) (n:num) DIV
          (FACT:num->num)
          ((n:num) -
           (SUC:num->num) ((CARD:(A->bool)->num) (s:A->bool))) =
          (n:num) *
          (if (F:bool)
           then 0
           else (FACT:num->num) ((n:num) - 1) DIV
                (FACT:num->num)
                ((n:num) - 1 - (CARD:(A->bool)->num) (s:A->bool))) [72]
      proof
        assume ~((n:num) <
                 (SUC:num->num) ((CARD:(A->bool)->num) (s:A->bool))) [73];
        ~(0 = 0)
        ==> (FACT:num->num) 0 DIV
            (FACT:num->num) (0 - 1 - (CARD:(A->bool)->num) (s:A->bool)) =
            0 *
            (FACT:num->num) (0 - 1) DIV
            (FACT:num->num) (0 - 1 - (CARD:(A->bool)->num) (s:A->bool)) [74]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [FACT; SUC_SUB1]),17,16,15,13,73;
        !(n':num).
            (~((n':num) = 0)
             ==> (FACT:num->num) (n':num) DIV
                 (FACT:num->num)
                 ((n':num) - 1 - (CARD:(A->bool)->num) (s:A->bool)) =
                 (n':num) *
                 (FACT:num->num) ((n':num) - 1) DIV
                 (FACT:num->num)
                 ((n':num) - 1 - (CARD:(A->bool)->num) (s:A->bool)))
            ==> ~((SUC:num->num) (n':num) = 0)
            ==> (FACT:num->num) ((SUC:num->num) (n':num)) DIV
                (FACT:num->num)
                ((SUC:num->num) (n':num) -
                 1 -
                 (CARD:(A->bool)->num) (s:A->bool)) =
                (SUC:num->num) (n':num) *
                (FACT:num->num) ((SUC:num->num) (n':num) - 1) DIV
                (FACT:num->num)
                ((SUC:num->num) (n':num) -
                 1 -
                 (CARD:(A->bool)->num) (s:A->bool)) [75]
        proof
          let n' be num;
          assume ~((n':num) = 0)
                 ==> (FACT:num->num) (n':num) DIV
                     (FACT:num->num)
                     ((n':num) - 1 - (CARD:(A->bool)->num) (s:A->bool)) =
                     (n':num) *
                     (FACT:num->num) ((n':num) - 1) DIV
                     (FACT:num->num)
                     ((n':num) - 1 - (CARD:(A->bool)->num) (s:A->bool)) [76];
          ~((SUC:num->num) (n':num) = 0)
          ==> ((SUC:num->num) (n':num) * (FACT:num->num) (n':num)) DIV
              (FACT:num->num)
              ((n':num) - (CARD:(A->bool)->num) (s:A->bool)) =
              (SUC:num->num) (n':num) *
              (FACT:num->num) (n':num) DIV
              (FACT:num->num)
              ((n':num) - (CARD:(A->bool)->num) (s:A->bool)) [77]
          proof
            assume ~((SUC:num->num) (n':num) = 0) [78];
            (n':num) - (CARD:(A->bool)->num) (s:A->bool) <= (n':num) [79]
              by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""] (ARITH_TAC),17,16,15,13,73,76,78;
            (FACT:num->num) (n':num) =
            (FACT:num->num) (n':num) DIV
            (FACT:num->num)
            ((n':num) - (CARD:(A->bool)->num) (s:A->bool)) *
            (FACT:num->num)
            ((n':num) - (CARD:(A->bool)->num) (s:A->bool)) [80]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC FACT_DIV_MULT),17,16,15,13,73,76,78,79;
            (SUC:num->num) (n':num) * (FACT:num->num) (n':num) =
            (SUC:num->num) (n':num) *
            (FACT:num->num) (n':num) DIV
            (FACT:num->num)
            ((n':num) - (CARD:(A->bool)->num) (s:A->bool)) *
            (FACT:num->num)
            ((n':num) - (CARD:(A->bool)->num) (s:A->bool)) [81]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (AP_TERM_TAC),17,16,15,13,73,76,78,80;
            (SUC:num->num) (n':num) * (FACT:num->num) (n':num) =
            ((SUC:num->num) (n':num) *
             (FACT:num->num) (n':num) DIV
             (FACT:num->num)
             ((n':num) - (CARD:(A->bool)->num) (s:A->bool))) *
            (FACT:num->num)
            ((n':num) - (CARD:(A->bool)->num) (s:A->bool)) +
            0 /\
            0 <
            (FACT:num->num)
            ((n':num) - (CARD:(A->bool)->num) (s:A->bool)) [82]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; FACT_LT; GSYM MULT_ASSOC]),17,16,15,13,73,76,78,81;
            ?(r:num).
                (SUC:num->num) (n':num) * (FACT:num->num) (n':num) =
                ((SUC:num->num) (n':num) *
                 (FACT:num->num) (n':num) DIV
                 (FACT:num->num)
                 ((n':num) - (CARD:(A->bool)->num) (s:A->bool))) *
                (FACT:num->num)
                ((n':num) - (CARD:(A->bool)->num) (s:A->bool)) +
                (r:num) /\
                (r:num) <
                (FACT:num->num)
                ((n':num) - (CARD:(A->bool)->num) (s:A->bool)) [83]
              by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (EXISTS_TAC (parse_term "0")),17,16,15,13,73,76,78,82;
          qed
            by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (MATCH_MP_TAC DIV_UNIQ),17,16,15,13,73,76,78,83;
        qed
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FACT; SUC_SUB1]),17,16,15,13,73,76,77;
        !(n:num).
            ~((n:num) = 0)
            ==> (FACT:num->num) (n:num) DIV
                (FACT:num->num)
                ((n:num) - 1 - (CARD:(A->bool)->num) (s:A->bool)) =
                (n:num) *
                (FACT:num->num) ((n:num) - 1) DIV
                (FACT:num->num)
                ((n:num) - 1 - (CARD:(A->bool)->num) (s:A->bool)) [84]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (INDUCT_TAC),17,16,15,13,73,74,75;
        ~((n:num) = 0)
        ==> (FACT:num->num) (n:num) DIV
            (FACT:num->num)
            ((n:num) - 1 - (CARD:(A->bool)->num) (s:A->bool)) =
            (n:num) *
            (FACT:num->num) ((n:num) - 1) DIV
            (FACT:num->num)
            ((n:num) - 1 - (CARD:(A->bool)->num) (s:A->bool)) [85]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (SPEC_TAC ((parse_term "n:num"), (parse_term "n:num"))),17,16,15,13,73,84;
        (FACT:num->num) (n:num) DIV
        (FACT:num->num)
        ((n:num) - 1 - (CARD:(A->bool)->num) (s:A->bool)) =
        (n:num) *
        (FACT:num->num) ((n:num) - 1) DIV
        (FACT:num->num)
        ((n:num) - 1 - (CARD:(A->bool)->num) (s:A->bool)) [86]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (UNDISCH_TAC (parse_term "~(n = 0)")),17,16,15,13,69,73,85;
        (FACT:num->num) (n:num) DIV
        (FACT:num->num)
        ((n:num) - (SUC:num->num) ((CARD:(A->bool)->num) (s:A->bool))) =
        (n:num) *
        (FACT:num->num) ((n:num) - 1) DIV
        (FACT:num->num)
        ((n:num) - 1 - (CARD:(A->bool)->num) (s:A->bool)) [87]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [ARITH_RULE (parse_term "n - SUC(m) = n - 1 - m")]),17,16,15,13,69,73,86;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES]),17,16,15,13,69,73,87;
      (if (n:num) < (SUC:num->num) ((CARD:(A->bool)->num) (s:A->bool))
       then 0
       else (FACT:num->num) (n:num) DIV
            (FACT:num->num)
            ((n:num) -
             (SUC:num->num) ((CARD:(A->bool)->num) (s:A->bool)))) =
      (n:num) *
      (if (n:num) < (SUC:num->num) ((CARD:(A->bool)->num) (s:A->bool))
       then 0
       else (FACT:num->num) ((n:num) - 1) DIV
            (FACT:num->num)
            ((n:num) - 1 - (CARD:(A->bool)->num) (s:A->bool))) [88]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (COND_CASES_TAC),17,16,15,13,69,70,72;
      (if (n:num) < (SUC:num->num) ((CARD:(A->bool)->num) (s:A->bool))
       then 0
       else (FACT:num->num) (n:num) DIV
            (FACT:num->num)
            ((n:num) -
             (SUC:num->num) ((CARD:(A->bool)->num) (s:A->bool)))) =
      (n:num) *
      (if (n:num) - 1 < (CARD:(A->bool)->num) (s:A->bool)
       then 0
       else (FACT:num->num) ((n:num) - 1) DIV
            (FACT:num->num)
            ((n:num) - 1 - (CARD:(A->bool)->num) (s:A->bool))) [89]
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_SIMP_TAC
  [ARITH_RULE (parse_term "~(n = 0) ==> (n - 1 < m <=> n < SUC m)")]),17,16,15,13,69,88;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC [MULT_CLAUSES; LT_0]),17,16,15,13,69,89;
    (if (n:num) < (SUC:num->num) ((CARD:(A->bool)->num) (s:A->bool))
     then 0
     else (FACT:num->num) (n:num) DIV
          (FACT:num->num)
          ((n:num) -
           (SUC:num->num) ((CARD:(A->bool)->num) (s:A->bool)))) =
    (n:num) *
    (if (n:num) - 1 < (CARD:(A->bool)->num) (s:A->bool)
     then 0
     else (FACT:num->num) ((n:num) - 1) DIV
          (FACT:num->num)
          ((n:num) - 1 - (CARD:(A->bool)->num) (s:A->bool))) [90]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (ASM_CASES_TAC (parse_term "n = 0")),17,16,15,13,66,68;
    !(y:B).
        (y:B) IN (t:B->bool)
        ==> {(f:A->B) | (f:A->B) IN
                        (s:A->bool) --> (t:B->bool) DELETE (y:B) /\
                        (!(u:A) (v:A).
                             (u:A) IN (s:A->bool) /\
                             (v:A) IN (s:A->bool) /\
                             (f:A->B) (u:A) = (f:A->B) (v:A)
                             ==> (u:A) = (v:A))} HAS_SIZE
            (if (n:num) - 1 < (CARD:(A->bool)->num) (s:A->bool)
             then 0
             else (FACT:num->num) ((n:num) - 1) DIV
                  (FACT:num->num)
                  ((n:num) - 1 - (CARD:(A->bool)->num) (s:A->bool))) [91]
    proof
      let y be B;
      (y:B) IN (t:B->bool)
      ==> {(f:A->B) | (f:A->B) IN
                      (s:A->bool) --> (t:B->bool) DELETE (y:B) /\
                      (!(u:A) (v:A).
                           (u:A) IN (s:A->bool) /\
                           (v:A) IN (s:A->bool) /\
                           (f:A->B) (u:A) = (f:A->B) (v:A)
                           ==> (u:A) = (v:A))} HAS_SIZE
          (if (n:num) - 1 < (CARD:(A->bool)->num) (s:A->bool)
           then 0
           else (FACT:num->num) ((n:num) - 1) DIV
                (FACT:num->num)
                ((n:num) - 1 - (CARD:(A->bool)->num) (s:A->bool))) [92]
      proof
        assume (y:B) IN (t:B->bool) [93];
        (y:B) IN (t:B->bool)
        ==> (FINITE:(B->bool)->bool) (t:B->bool) /\
            (CARD:(B->bool)->num) (t:B->bool) = (n:num)
        ==> (CARD:(A->bool)->num) (s:A->bool) =
            (CARD:(A->bool)->num) (s:A->bool) /\
            (t:B->bool) DELETE (y:B) HAS_SIZE (n:num) - 1 [94]
        proof
          assume (y:B) IN (t:B->bool) [95];
          assume (FINITE:(B->bool)->bool) (t:B->bool) /\
                 (CARD:(B->bool)->num) (t:B->bool) = (n:num) [96];
        qed
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_SIMP_TAC [HAS_SIZE; FINITE_DELETE; CARD_DELETE]),16,15,96,95;
        (CARD:(A->bool)->num) (s:A->bool) =
        (CARD:(A->bool)->num) (s:A->bool) /\
        (t:B->bool) DELETE (y:B) HAS_SIZE (n:num) - 1 [97]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (RULE_ASSUM_TAC (REWRITE_RULE [HAS_SIZE])),16,15,13,93,94;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),17,16,15,13,93,97;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_TAC),17,16,15,13,92;
    (t:B->bool) HAS_SIZE (n:num) /\
    (!(y:B).
         (y:B) IN (t:B->bool)
         ==> {(f:A->B) | (f:A->B) IN
                         (s:A->bool) --> (t:B->bool) DELETE (y:B) /\
                         (!(u:A) (v:A).
                              (u:A) IN (s:A->bool) /\
                              (v:A) IN (s:A->bool) /\
                              (f:A->B) (u:A) = (f:A->B) (v:A)
                              ==> (u:A) = (v:A))} HAS_SIZE
             (if (n:num) - 1 < (CARD:(A->bool)->num) (s:A->bool)
              then 0
              else (FACT:num->num) ((n:num) - 1) DIV
                   (FACT:num->num)
                   ((n:num) - 1 - (CARD:(A->bool)->num) (s:A->bool)))) [98]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),17,16,15,13,91;
    {(y:B),(g:A->B) | (y:B) IN (t:B->bool) /\
                      (g:A->B) IN
                      {(f:A->B) | (f:A->B) IN
                                  (s:A->bool) -->
                                  (t:B->bool) DELETE (y:B) /\
                                  (!(u:A) (v:A).
                                       (u:A) IN (s:A->bool) /\
                                       (v:A) IN (s:A->bool) /\
                                       (f:A->B) (u:A) = (f:A->B) (v:A)
                                       ==> (u:A) = (v:A))}} HAS_SIZE
    (n:num) *
    (if (n:num) - 1 < (CARD:(A->bool)->num) (s:A->bool)
     then 0
     else (FACT:num->num) ((n:num) - 1) DIV
          (FACT:num->num)
          ((n:num) - 1 - (CARD:(A->bool)->num) (s:A->bool))) [99]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_PRODUCT_DEPENDENT),17,16,15,13,98;
    {(y:B),(g:A->B) | (y:B) IN (t:B->bool) /\
                      (g:A->B) IN
                      {(f:A->B) | (f:A->B) IN
                                  (s:A->bool) -->
                                  (t:B->bool) DELETE (y:B) /\
                                  (!(u:A) (v:A).
                                       (u:A) IN (s:A->bool) /\
                                       (v:A) IN (s:A->bool) /\
                                       (f:A->B) (u:A) = (f:A->B) (v:A)
                                       ==> (u:A) = (v:A))}} HAS_SIZE
    (if (n:num) < (SUC:num->num) ((CARD:(A->bool)->num) (s:A->bool))
     then 0
     else (FACT:num->num) (n:num) DIV
          (FACT:num->num)
          ((n:num) -
           (SUC:num->num) ((CARD:(A->bool)->num) (s:A->bool)))) [100] by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "(if n < SUC (CARD s) then 0 else FACT n DIV FACT (n - SUC (CARD s))) =\n    n * (if (n - 1) < CARD(s:A->bool) then 0\n         else FACT(n - 1) DIV FACT (n - 1 - CARD s))")
  SUBST1_TAC),17,16,15,13,90,99;
    {(y:B),(g:A->B) | (y:B) IN (t:B->bool) /\
                      (g:A->B) IN
                      {(f:A->B) | (f:A->B) IN
                                  (s:A->bool) -->
                                  (t:B->bool) DELETE (y:B) /\
                                  (!(u:A) (v:A).
                                       (u:A) IN (s:A->bool) /\
                                       (v:A) IN (s:A->bool) /\
                                       (f:A->B) (u:A) = (f:A->B) (v:A)
                                       ==> (u:A) = (v:A))}} HAS_SIZE
    (if (n:num) < (CARD:(A->bool)->num) ((x:A) INSERT (s:A->bool))
     then 0
     else (FACT:num->num) (n:num) DIV
          (FACT:num->num)
          ((n:num) - (CARD:(A->bool)->num) ((x:A) INSERT (s:A->bool)))) [101]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_SIMP_TAC [CARD_CLAUSES; EXP]),17,16,15,13,100;
    {(y:B),(g:A->B) | (y:B) IN (t:B->bool) /\
                      (g:A->B) IN
                      {(f:A->B) | (f:A->B) IN
                                  (s:A->bool) -->
                                  (t:B->bool) DELETE (y:B) /\
                                  (!(u:A) (v:A).
                                       (u:A) IN (s:A->bool) /\
                                       (v:A) IN (s:A->bool) /\
                                       (f:A->B) (u:A) = (f:A->B) (v:A)
                                       ==> (u:A) = (v:A))}} HAS_SIZE
    (if (n:num) < (m:num)
     then 0
     else (FACT:num->num) (n:num) DIV
          (FACT:num->num) ((n:num) - (m:num))) [102]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) SUBST_ALL_TAC SYM)),17,16,15,14,13,101;
    ((((/\) :bool->bool->bool)
      (((!) :(B#(A->B)->bool)->bool)
       (\(x' :B#(A->B)).
        (((!) :(B#(A->B)->bool)->bool)
         (\(y :B#(A->B)).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((IN) :B#(A->B)->(B#(A->B)->bool)->bool)
                (x' :B#(A->B)))
               ((GSPEC :(B#(A->B)->bool)->B#(A->B)->bool)
                (\(v :B#(A->B)).
                 (((?) :(B->bool)->bool)
                  (\(y :B).
                   (((?) :((A->B)->bool)->bool)
                    (\(g :A->B).
                     ((((SETSPEC :B#(A->B)->bool->B#(A->B)->bool)
                        (v :B#(A->B)))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :B->(B->bool)->bool) (y :B))
                          (t :B->bool)))
                        ((((IN) :(A->B)->((A->B)->bool)->bool)
                          (g :A->B))
                         ((GSPEC :((A->B)->bool)->(A->B)->bool)
                          (\(v :A->B).
                           (((?) :((A->B)->bool)->bool)
                            (\(f :A->B).
                             ((((SETSPEC :(A->B)->bool->(A->B)->bool)
                                (v :A->B))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :(A->B)->((A->B)->bool)->bool)
                                   (f :A->B))
                                  ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                                    (s :A->bool))
                                   ((((DELETE) :(B->bool)->B->B->bool)
                                     (t :B->bool)) (y :B)))))
                                (((!) :(A->bool)->bool)
                                 (\(u :A).
                                  (((!) :(A->bool)->bool)
                                   (\(v :A).
                                    ((((==>) :bool->bool->bool)
                                      ((((/\) :bool->bool->bool)
                                        ((((IN) :A->(A->bool)->bool)
                                          (u :A)) (s :A->bool)))
                                       ((((/\) :bool->bool->bool)
                                         ((((IN) :A->(A->bool)->bool)
                                           (v :A)) (s :A->bool)))
                                        ((((=) :B->B->bool)
                                          ((f :A->B) (u :A)))
                                         ((f :A->B) (v :A))))))
                                     ((((=) :A->A->bool) (u :A))
                                      (v :A))))))))) (f :A->B)))))))))
                      ((((,) :B->(A->B)->B#(A->B)) (y :B)) (g :A->B)))))))))))
             ((((/\) :bool->bool->bool)
               ((((IN) :B#(A->B)->(B#(A->B)->bool)->bool)
                 (y :B#(A->B)))
                ((GSPEC :(B#(A->B)->bool)->B#(A->B)->bool)
                 (\(v :B#(A->B)).
                  (((?) :(B->bool)->bool)
                   (\(y :B).
                    (((?) :((A->B)->bool)->bool)
                     (\(g :A->B).
                      ((((SETSPEC :B#(A->B)->bool->B#(A->B)->bool)
                         (v :B#(A->B)))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :B->(B->bool)->bool) (y :B))
                           (t :B->bool)))
                         ((((IN) :(A->B)->((A->B)->bool)->bool)
                           (g :A->B))
                          ((GSPEC :((A->B)->bool)->(A->B)->bool)
                           (\(v :A->B).
                            (((?) :((A->B)->bool)->bool)
                             (\(f :A->B).
                              ((((SETSPEC :(A->B)->bool->(A->B)->bool)
                                 (v :A->B))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :(A->B)->((A->B)->bool)->bool)
                                    (f :A->B))
                                   ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                                     (s :A->bool))
                                    ((((DELETE) :(B->bool)->B->B->bool)
                                      (t :B->bool)) (y :B)))))
                                 (((!) :(A->bool)->bool)
                                  (\(u :A).
                                   (((!) :(A->bool)->bool)
                                    (\(v :A).
                                     ((((==>) :bool->bool->bool)
                                       ((((/\) :bool->bool->bool)
                                         ((((IN) :A->(A->bool)->bool)
                                           (u :A)) (s :A->bool)))
                                        ((((/\) :bool->bool->bool)
                                          ((((IN) :A->(A->bool)->bool)
                                            (v :A)) (s :A->bool)))
                                         ((((=) :B->B->bool)
                                           ((f :A->B) (u :A)))
                                          ((f :A->B) (v :A))))))
                                      ((((=) :A->A->bool) (u :A))
                                       (v :A))))))))) (f :A->B)))))))))
                       ((((,) :B->(A->B)->B#(A->B)) (y :B)) (g :A->B)))))))))))
              ((((=) :(A->B)->(A->B)->bool)
                (((GABS :((B#(A->B)->A->B)->bool)->B#(A->B)->A->B)
                  (\(f :B#(A->B)->A->B).
                   (((!) :(B->bool)->bool)
                    (\(y :B).
                     (((!) :((A->B)->bool)->bool)
                      (\(g :A->B).
                       (((GEQ :(A->B)->(A->B)->bool)
                         ((f :B#(A->B)->A->B)
                          ((((,) :B->(A->B)->B#(A->B)) (y :B))
                           (g :A->B))))
                        (\(u :A).
                         ((((COND :bool->B->B->B)
                            ((((=) :A->A->bool) (u :A)) (x :A)))
                           (y :B)) ((g :A->B) (u :A)))))))))))
                 (x' :B#(A->B))))
               (((GABS :((B#(A->B)->A->B)->bool)->B#(A->B)->A->B)
                 (\(f :B#(A->B)->A->B).
                  (((!) :(B->bool)->bool)
                   (\(y :B).
                    (((!) :((A->B)->bool)->bool)
                     (\(g :A->B).
                      (((GEQ :(A->B)->(A->B)->bool)
                        ((f :B#(A->B)->A->B)
                         ((((,) :B->(A->B)->B#(A->B)) (y :B))
                          (g :A->B))))
                       (\(u :A).
                        ((((COND :bool->B->B->B)
                           ((((=) :A->A->bool) (u :A)) (x :A))) (y :B))
                         ((g :A->B) (u :A))))))))))) (y :B#(A->B)))))))
           ((((=) :B#(A->B)->B#(A->B)->bool) (x' :B#(A->B)))
            (y :B#(A->B)))))))))
     ((((HAS_SIZE) :(B#(A->B)->bool)->num->bool)
       ((GSPEC :(B#(A->B)->bool)->B#(A->B)->bool)
        (\(v :B#(A->B)).
         (((?) :(B->bool)->bool)
          (\(y :B).
           (((?) :((A->B)->bool)->bool)
            (\(g :A->B).
             ((((SETSPEC :B#(A->B)->bool->B#(A->B)->bool)
                (v :B#(A->B)))
               ((((/\) :bool->bool->bool)
                 ((((IN) :B->(B->bool)->bool) (y :B)) (t :B->bool)))
                ((((IN) :(A->B)->((A->B)->bool)->bool) (g :A->B))
                 ((GSPEC :((A->B)->bool)->(A->B)->bool)
                  (\(v :A->B).
                   (((?) :((A->B)->bool)->bool)
                    (\(f :A->B).
                     ((((SETSPEC :(A->B)->bool->(A->B)->bool)
                        (v :A->B))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :(A->B)->((A->B)->bool)->bool)
                           (f :A->B))
                          ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                            (s :A->bool))
                           ((((DELETE) :(B->bool)->B->B->bool)
                             (t :B->bool)) (y :B)))))
                        (((!) :(A->bool)->bool)
                         (\(u :A).
                          (((!) :(A->bool)->bool)
                           (\(v :A).
                            ((((==>) :bool->bool->bool)
                              ((((/\) :bool->bool->bool)
                                ((((IN) :A->(A->bool)->bool) (u :A))
                                 (s :A->bool)))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :A->(A->bool)->bool) (v :A))
                                  (s :A->bool)))
                                ((((=) :B->B->bool) ((f :A->B) (u :A)))
                                 ((f :A->B) (v :A))))))
                             ((((=) :A->A->bool) (u :A)) (v :A)))))))))
                      (f :A->B)))))))))
              ((((,) :B->(A->B)->B#(A->B)) (y :B)) (g :A->B))))))))))
      ((((COND :bool->num->num->num)
         ((((<) :num->num->bool) (n :num)) (m :num)))
        ((NUMERAL :num->num) (_0 :num)))
       ((((DIV) :num->num->num) ((FACT :num->num) (n :num)))
        ((FACT :num->num) ((((-) :num->num->num) (n :num)) (m :num))))))) [103]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (CONJ_TAC),17,16,15,14,13,65,102;
    (IMAGE:(B#(A->B)->A->B)->(B#(A->B)->bool)->(A->B)->bool)
    (\((y:B),(g:A->B)) (u:A).
         if (u:A) = (x:A) then (y:B) else (g:A->B) (u:A))
    {(y:B),(g:A->B) | (y:B) IN (t:B->bool) /\
                      (g:A->B) IN
                      {(f:A->B) | (f:A->B) IN
                                  (s:A->bool) -->
                                  (t:B->bool) DELETE (y:B) /\
                                  (!(u:A) (v:A).
                                       (u:A) IN (s:A->bool) /\
                                       (v:A) IN (s:A->bool) /\
                                       (f:A->B) (u:A) = (f:A->B) (v:A)
                                       ==> (u:A) = (v:A))}} HAS_SIZE
    (if (n:num) < (m:num)
     then 0
     else (FACT:num->num) (n:num) DIV
          (FACT:num->num) ((n:num) - (m:num))) [104]
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (MATCH_MP_TAC HAS_SIZE_IMAGE_INJ),17,16,15,14,13,103;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 2 (SUBGOAL_THEN
  (parse_term
     "{f | f IN (x INSERT s) --> t /\\\n    (!u v. u IN (x INSERT s) /\\ v IN (x INSERT s) /\\ f u = f v ==> u = v)} =\n        IMAGE (\\(y:B,g) u:A. if u = x then y else g(u))\n              {y,g | y IN t /\\\n                     g IN {f | f IN (s --> (t DELETE y)) /\\\n                               !u v. u IN s /\\ v IN s /\\ f u = f v ==> u = v}}")
  SUBST1_TAC),17,16,15,14,13,41,104;
  !(x:A) (s:A->bool).
      (!(t:B->bool) (m:num) (n:num).
           (CARD:(A->bool)->num) (s:A->bool) = (m:num) /\
           (t:B->bool) HAS_SIZE (n:num)
           ==> {(f:A->B) | (f:A->B) IN (s:A->bool) --> (t:B->bool) /\
                           (!(x:A) (y:A).
                                (x:A) IN (s:A->bool) /\
                                (y:A) IN (s:A->bool) /\
                                (f:A->B) (x:A) = (f:A->B) (y:A)
                                ==> (x:A) = (y:A))} HAS_SIZE
               (if (n:num) < (m:num)
                then 0
                else (FACT:num->num) (n:num) DIV
                     (FACT:num->num) ((n:num) - (m:num)))) /\
      ~((x:A) IN (s:A->bool)) /\
      (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (!(t:B->bool) (m:num) (n:num).
               (CARD:(A->bool)->num) ((x:A) INSERT (s:A->bool)) =
               (m:num) /\
               (t:B->bool) HAS_SIZE (n:num)
               ==> {(f:A->B) | (f:A->B) IN
                               (x:A) INSERT (s:A->bool) --> (t:B->bool) /\
                               (!(x':A) (y:A).
                                    (x':A) IN (x:A) INSERT (s:A->bool) /\
                                    (y:A) IN (x:A) INSERT (s:A->bool) /\
                                    (f:A->B) (x':A) = (f:A->B) (y:A)
                                    ==> (x':A) = (y:A))} HAS_SIZE
                   (if (n:num) < (m:num)
                    then 0
                    else (FACT:num->num) (n:num) DIV
                         (FACT:num->num) ((n:num) - (m:num)))) [105]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),12;
  (((!) :(A->bool)->bool)
   (\(x :A).
    (((!) :((A->bool)->bool)->bool)
     (\(s :A->bool).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          (((!) :((B->bool)->bool)->bool)
           (\(t :B->bool).
            (((!) :(num->bool)->bool)
             (\(m :num).
              (((!) :(num->bool)->bool)
               (\(n :num).
                ((((==>) :bool->bool->bool)
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(A->bool)->num) (s :A->bool))) (m :num)))
                   ((((/\) :bool->bool->bool)
                     ((FINITE :(B->bool)->bool) (t :B->bool)))
                    ((((=) :num->num->bool)
                      ((CARD :(B->bool)->num) (t :B->bool))) (n :num)))))
                 ((((/\) :bool->bool->bool)
                   ((FINITE :((A->B)->bool)->bool)
                    ((GSPEC :((A->B)->bool)->(A->B)->bool)
                     (\(v :A->B).
                      (((?) :((A->B)->bool)->bool)
                       (\(f :A->B).
                        ((((SETSPEC :(A->B)->bool->(A->B)->bool)
                           (v :A->B))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :(A->B)->((A->B)->bool)->bool)
                              (f :A->B))
                             ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                               (s :A->bool)) (t :B->bool))))
                           (((!) :(A->bool)->bool)
                            (\(x :A).
                             (((!) :(A->bool)->bool)
                              (\(y :A).
                               ((((==>) :bool->bool->bool)
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :A->(A->bool)->bool) (x :A))
                                    (s :A->bool)))
                                  ((((/\) :bool->bool->bool)
                                    ((((IN) :A->(A->bool)->bool)
                                      (y :A)) (s :A->bool)))
                                   ((((=) :B->B->bool)
                                     ((f :A->B) (x :A)))
                                    ((f :A->B) (y :A))))))
                                ((((=) :A->A->bool) (x :A)) (y :A)))))))))
                         (f :A->B))))))))
                  ((((=) :num->num->bool)
                    ((CARD :((A->B)->bool)->num)
                     ((GSPEC :((A->B)->bool)->(A->B)->bool)
                      (\(v :A->B).
                       (((?) :((A->B)->bool)->bool)
                        (\(f :A->B).
                         ((((SETSPEC :(A->B)->bool->(A->B)->bool)
                            (v :A->B))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :(A->B)->((A->B)->bool)->bool)
                               (f :A->B))
                              ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                                (s :A->bool)) (t :B->bool))))
                            (((!) :(A->bool)->bool)
                             (\(x :A).
                              (((!) :(A->bool)->bool)
                               (\(y :A).
                                ((((==>) :bool->bool->bool)
                                  ((((/\) :bool->bool->bool)
                                    ((((IN) :A->(A->bool)->bool)
                                      (x :A)) (s :A->bool)))
                                   ((((/\) :bool->bool->bool)
                                     ((((IN) :A->(A->bool)->bool)
                                       (y :A)) (s :A->bool)))
                                    ((((=) :B->B->bool)
                                      ((f :A->B) (x :A)))
                                     ((f :A->B) (y :A))))))
                                 ((((=) :A->A->bool) (x :A)) (y :A)))))))))
                          (f :A->B))))))))
                   ((((COND :bool->num->num->num)
                      ((((<) :num->num->bool) (n :num)) (m :num)))
                     ((NUMERAL :num->num) (_0 :num)))
                    ((((DIV) :num->num->num)
                      ((FACT :num->num) (n :num)))
                     ((FACT :num->num)
                      ((((-) :num->num->num) (n :num)) (m :num)))))))))))))))
         ((((/\) :bool->bool->bool)
           (((~) :bool->bool)
            ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool))))
          ((FINITE :(A->bool)->bool) (s :A->bool)))))
       (((!) :((B->bool)->bool)->bool)
        (\(t :B->bool).
         (((!) :(num->bool)->bool)
          (\(m :num).
           (((!) :(num->bool)->bool)
            (\(n :num).
             ((((==>) :bool->bool->bool)
               ((((/\) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((CARD :(A->bool)->num)
                    ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                     (s :A->bool)))) (m :num)))
                ((((/\) :bool->bool->bool)
                  ((FINITE :(B->bool)->bool) (t :B->bool)))
                 ((((=) :num->num->bool)
                   ((CARD :(B->bool)->num) (t :B->bool))) (n :num)))))
              ((((/\) :bool->bool->bool)
                ((FINITE :((A->B)->bool)->bool)
                 ((GSPEC :((A->B)->bool)->(A->B)->bool)
                  (\(v :A->B).
                   (((?) :((A->B)->bool)->bool)
                    (\(f :A->B).
                     ((((SETSPEC :(A->B)->bool->(A->B)->bool)
                        (v :A->B))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :(A->B)->((A->B)->bool)->bool)
                           (f :A->B))
                          ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                            ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                             (s :A->bool))) (t :B->bool))))
                        (((!) :(A->bool)->bool)
                         (\(x' :A).
                          (((!) :(A->bool)->bool)
                           (\(y :A).
                            ((((==>) :bool->bool->bool)
                              ((((/\) :bool->bool->bool)
                                ((((IN) :A->(A->bool)->bool) (x' :A))
                                 ((((INSERT) :A->(A->bool)->A->bool)
                                   (x :A)) (s :A->bool))))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :A->(A->bool)->bool) (y :A))
                                  ((((INSERT) :A->(A->bool)->A->bool)
                                    (x :A)) (s :A->bool))))
                                ((((=) :B->B->bool)
                                  ((f :A->B) (x' :A)))
                                 ((f :A->B) (y :A))))))
                             ((((=) :A->A->bool) (x' :A)) (y :A)))))))))
                      (f :A->B))))))))
               ((((=) :num->num->bool)
                 ((CARD :((A->B)->bool)->num)
                  ((GSPEC :((A->B)->bool)->(A->B)->bool)
                   (\(v :A->B).
                    (((?) :((A->B)->bool)->bool)
                     (\(f :A->B).
                      ((((SETSPEC :(A->B)->bool->(A->B)->bool)
                         (v :A->B))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :(A->B)->((A->B)->bool)->bool)
                            (f :A->B))
                           ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                             ((((INSERT) :A->(A->bool)->A->bool)
                               (x :A)) (s :A->bool))) (t :B->bool))))
                         (((!) :(A->bool)->bool)
                          (\(x' :A).
                           (((!) :(A->bool)->bool)
                            (\(y :A).
                             ((((==>) :bool->bool->bool)
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :A->(A->bool)->bool) (x' :A))
                                  ((((INSERT) :A->(A->bool)->A->bool)
                                    (x :A)) (s :A->bool))))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :A->(A->bool)->bool) (y :A))
                                   ((((INSERT) :A->(A->bool)->A->bool)
                                     (x :A)) (s :A->bool))))
                                 ((((=) :B->B->bool)
                                   ((f :A->B) (x' :A)))
                                  ((f :A->B) (y :A))))))
                              ((((=) :A->A->bool) (x' :A)) (y :A)))))))))
                       (f :A->B))))))))
                ((((COND :bool->num->num->num)
                   ((((<) :num->num->bool) (n :num)) (m :num)))
                  ((NUMERAL :num->num) (_0 :num)))
                 ((((DIV) :num->num->num) ((FACT :num->num) (n :num)))
                  ((FACT :num->num)
                   ((((-) :num->num->num) (n :num)) (m :num))))))))))))))))))) [106]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [GSYM HAS_SIZE]),105;
  ((((/\) :bool->bool->bool)
    (((!) :((B->bool)->bool)->bool)
     (\(t :B->bool).
      (((!) :(num->bool)->bool)
       (\(m :num).
        (((!) :(num->bool)->bool)
         (\(n :num).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((((=) :num->num->bool)
                ((CARD :(A->bool)->num) (EMPTY :A->bool))) (m :num)))
             ((((/\) :bool->bool->bool)
               ((FINITE :(B->bool)->bool) (t :B->bool)))
              ((((=) :num->num->bool)
                ((CARD :(B->bool)->num) (t :B->bool))) (n :num)))))
           ((((/\) :bool->bool->bool)
             ((FINITE :((A->B)->bool)->bool)
              ((GSPEC :((A->B)->bool)->(A->B)->bool)
               (\(v :A->B).
                (((?) :((A->B)->bool)->bool)
                 (\(f :A->B).
                  ((((SETSPEC :(A->B)->bool->(A->B)->bool) (v :A->B))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :(A->B)->((A->B)->bool)->bool) (f :A->B))
                       ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                         (EMPTY :A->bool)) (t :B->bool))))
                     (((!) :(A->bool)->bool)
                      (\(x :A).
                       (((!) :(A->bool)->bool)
                        (\(y :A).
                         ((((==>) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             ((((IN) :A->(A->bool)->bool) (x :A))
                              (EMPTY :A->bool)))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :A->(A->bool)->bool) (y :A))
                               (EMPTY :A->bool)))
                             ((((=) :B->B->bool) ((f :A->B) (x :A)))
                              ((f :A->B) (y :A))))))
                          ((((=) :A->A->bool) (x :A)) (y :A)))))))))
                   (f :A->B))))))))
            ((((=) :num->num->bool)
              ((CARD :((A->B)->bool)->num)
               ((GSPEC :((A->B)->bool)->(A->B)->bool)
                (\(v :A->B).
                 (((?) :((A->B)->bool)->bool)
                  (\(f :A->B).
                   ((((SETSPEC :(A->B)->bool->(A->B)->bool) (v :A->B))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :(A->B)->((A->B)->bool)->bool)
                         (f :A->B))
                        ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                          (EMPTY :A->bool)) (t :B->bool))))
                      (((!) :(A->bool)->bool)
                       (\(x :A).
                        (((!) :(A->bool)->bool)
                         (\(y :A).
                          ((((==>) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((((IN) :A->(A->bool)->bool) (x :A))
                               (EMPTY :A->bool)))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :A->(A->bool)->bool) (y :A))
                                (EMPTY :A->bool)))
                              ((((=) :B->B->bool) ((f :A->B) (x :A)))
                               ((f :A->B) (y :A))))))
                           ((((=) :A->A->bool) (x :A)) (y :A)))))))))
                    (f :A->B))))))))
             ((((COND :bool->num->num->num)
                ((((<) :num->num->bool) (n :num)) (m :num)))
               ((NUMERAL :num->num) (_0 :num)))
              ((((DIV) :num->num->num) ((FACT :num->num) (n :num)))
               ((FACT :num->num)
                ((((-) :num->num->num) (n :num)) (m :num)))))))))))))))
   (((!) :(A->bool)->bool)
    (\(x :A).
     (((!) :((A->bool)->bool)->bool)
      (\(s :A->bool).
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           (((!) :((B->bool)->bool)->bool)
            (\(t :B->bool).
             (((!) :(num->bool)->bool)
              (\(m :num).
               (((!) :(num->bool)->bool)
                (\(n :num).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((CARD :(A->bool)->num) (s :A->bool))) (m :num)))
                    ((((/\) :bool->bool->bool)
                      ((FINITE :(B->bool)->bool) (t :B->bool)))
                     ((((=) :num->num->bool)
                       ((CARD :(B->bool)->num) (t :B->bool))) (n :num)))))
                  ((((/\) :bool->bool->bool)
                    ((FINITE :((A->B)->bool)->bool)
                     ((GSPEC :((A->B)->bool)->(A->B)->bool)
                      (\(v :A->B).
                       (((?) :((A->B)->bool)->bool)
                        (\(f :A->B).
                         ((((SETSPEC :(A->B)->bool->(A->B)->bool)
                            (v :A->B))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :(A->B)->((A->B)->bool)->bool)
                               (f :A->B))
                              ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                                (s :A->bool)) (t :B->bool))))
                            (((!) :(A->bool)->bool)
                             (\(x :A).
                              (((!) :(A->bool)->bool)
                               (\(y :A).
                                ((((==>) :bool->bool->bool)
                                  ((((/\) :bool->bool->bool)
                                    ((((IN) :A->(A->bool)->bool)
                                      (x :A)) (s :A->bool)))
                                   ((((/\) :bool->bool->bool)
                                     ((((IN) :A->(A->bool)->bool)
                                       (y :A)) (s :A->bool)))
                                    ((((=) :B->B->bool)
                                      ((f :A->B) (x :A)))
                                     ((f :A->B) (y :A))))))
                                 ((((=) :A->A->bool) (x :A)) (y :A)))))))))
                          (f :A->B))))))))
                   ((((=) :num->num->bool)
                     ((CARD :((A->B)->bool)->num)
                      ((GSPEC :((A->B)->bool)->(A->B)->bool)
                       (\(v :A->B).
                        (((?) :((A->B)->bool)->bool)
                         (\(f :A->B).
                          ((((SETSPEC :(A->B)->bool->(A->B)->bool)
                             (v :A->B))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :(A->B)->((A->B)->bool)->bool)
                                (f :A->B))
                               ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                                 (s :A->bool)) (t :B->bool))))
                             (((!) :(A->bool)->bool)
                              (\(x :A).
                               (((!) :(A->bool)->bool)
                                (\(y :A).
                                 ((((==>) :bool->bool->bool)
                                   ((((/\) :bool->bool->bool)
                                     ((((IN) :A->(A->bool)->bool)
                                       (x :A)) (s :A->bool)))
                                    ((((/\) :bool->bool->bool)
                                      ((((IN) :A->(A->bool)->bool)
                                        (y :A)) (s :A->bool)))
                                     ((((=) :B->B->bool)
                                       ((f :A->B) (x :A)))
                                      ((f :A->B) (y :A))))))
                                  ((((=) :A->A->bool) (x :A)) (y :A)))))))))
                           (f :A->B))))))))
                    ((((COND :bool->num->num->num)
                       ((((<) :num->num->bool) (n :num)) (m :num)))
                      ((NUMERAL :num->num) (_0 :num)))
                     ((((DIV) :num->num->num)
                       ((FACT :num->num) (n :num)))
                      ((FACT :num->num)
                       ((((-) :num->num->num) (n :num)) (m :num)))))))))))))))
          ((((/\) :bool->bool->bool)
            (((~) :bool->bool)
             ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool))))
           ((FINITE :(A->bool)->bool) (s :A->bool)))))
        (((!) :((B->bool)->bool)->bool)
         (\(t :B->bool).
          (((!) :(num->bool)->bool)
           (\(m :num).
            (((!) :(num->bool)->bool)
             (\(n :num).
              ((((==>) :bool->bool->bool)
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((CARD :(A->bool)->num)
                     ((((INSERT) :A->(A->bool)->A->bool) (x :A))
                      (s :A->bool)))) (m :num)))
                 ((((/\) :bool->bool->bool)
                   ((FINITE :(B->bool)->bool) (t :B->bool)))
                  ((((=) :num->num->bool)
                    ((CARD :(B->bool)->num) (t :B->bool))) (n :num)))))
               ((((/\) :bool->bool->bool)
                 ((FINITE :((A->B)->bool)->bool)
                  ((GSPEC :((A->B)->bool)->(A->B)->bool)
                   (\(v :A->B).
                    (((?) :((A->B)->bool)->bool)
                     (\(f :A->B).
                      ((((SETSPEC :(A->B)->bool->(A->B)->bool)
                         (v :A->B))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :(A->B)->((A->B)->bool)->bool)
                            (f :A->B))
                           ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                             ((((INSERT) :A->(A->bool)->A->bool)
                               (x :A)) (s :A->bool))) (t :B->bool))))
                         (((!) :(A->bool)->bool)
                          (\(x' :A).
                           (((!) :(A->bool)->bool)
                            (\(y :A).
                             ((((==>) :bool->bool->bool)
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :A->(A->bool)->bool) (x' :A))
                                  ((((INSERT) :A->(A->bool)->A->bool)
                                    (x :A)) (s :A->bool))))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :A->(A->bool)->bool) (y :A))
                                   ((((INSERT) :A->(A->bool)->A->bool)
                                     (x :A)) (s :A->bool))))
                                 ((((=) :B->B->bool)
                                   ((f :A->B) (x' :A)))
                                  ((f :A->B) (y :A))))))
                              ((((=) :A->A->bool) (x' :A)) (y :A)))))))))
                       (f :A->B))))))))
                ((((=) :num->num->bool)
                  ((CARD :((A->B)->bool)->num)
                   ((GSPEC :((A->B)->bool)->(A->B)->bool)
                    (\(v :A->B).
                     (((?) :((A->B)->bool)->bool)
                      (\(f :A->B).
                       ((((SETSPEC :(A->B)->bool->(A->B)->bool)
                          (v :A->B))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :(A->B)->((A->B)->bool)->bool)
                             (f :A->B))
                            ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                              ((((INSERT) :A->(A->bool)->A->bool)
                                (x :A)) (s :A->bool))) (t :B->bool))))
                          (((!) :(A->bool)->bool)
                           (\(x' :A).
                            (((!) :(A->bool)->bool)
                             (\(y :A).
                              ((((==>) :bool->bool->bool)
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :A->(A->bool)->bool) (x' :A))
                                   ((((INSERT) :A->(A->bool)->A->bool)
                                     (x :A)) (s :A->bool))))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :A->(A->bool)->bool) (y :A))
                                    ((((INSERT) :A->(A->bool)->A->bool)
                                      (x :A)) (s :A->bool))))
                                  ((((=) :B->B->bool)
                                    ((f :A->B) (x' :A)))
                                   ((f :A->B) (y :A))))))
                               ((((=) :A->A->bool) (x' :A)) (y :A)))))))))
                        (f :A->B))))))))
                 ((((COND :bool->num->num->num)
                    ((((<) :num->num->bool) (n :num)) (m :num)))
                   ((NUMERAL :num->num) (_0 :num)))
                  ((((DIV) :num->num->num) ((FACT :num->num) (n :num)))
                   ((FACT :num->num)
                    ((((-) :num->num->num) (n :num)) (m :num)))))))))))))))))))) [107]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),11,106;
  (((!) :((A->bool)->bool)->bool)
   (\(s :A->bool).
    ((((==>) :bool->bool->bool)
      ((FINITE :(A->bool)->bool) (s :A->bool)))
     (((!) :((B->bool)->bool)->bool)
      (\(t :B->bool).
       (((!) :(num->bool)->bool)
        (\(m :num).
         (((!) :(num->bool)->bool)
          (\(n :num).
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((=) :num->num->bool)
                 ((CARD :(A->bool)->num) (s :A->bool))) (m :num)))
              ((((/\) :bool->bool->bool)
                ((FINITE :(B->bool)->bool) (t :B->bool)))
               ((((=) :num->num->bool)
                 ((CARD :(B->bool)->num) (t :B->bool))) (n :num)))))
            ((((/\) :bool->bool->bool)
              ((FINITE :((A->B)->bool)->bool)
               ((GSPEC :((A->B)->bool)->(A->B)->bool)
                (\(v :A->B).
                 (((?) :((A->B)->bool)->bool)
                  (\(f :A->B).
                   ((((SETSPEC :(A->B)->bool->(A->B)->bool) (v :A->B))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :(A->B)->((A->B)->bool)->bool)
                         (f :A->B))
                        ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                          (s :A->bool)) (t :B->bool))))
                      (((!) :(A->bool)->bool)
                       (\(x :A).
                        (((!) :(A->bool)->bool)
                         (\(y :A).
                          ((((==>) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((((IN) :A->(A->bool)->bool) (x :A))
                               (s :A->bool)))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :A->(A->bool)->bool) (y :A))
                                (s :A->bool)))
                              ((((=) :B->B->bool) ((f :A->B) (x :A)))
                               ((f :A->B) (y :A))))))
                           ((((=) :A->A->bool) (x :A)) (y :A)))))))))
                    (f :A->B))))))))
             ((((=) :num->num->bool)
               ((CARD :((A->B)->bool)->num)
                ((GSPEC :((A->B)->bool)->(A->B)->bool)
                 (\(v :A->B).
                  (((?) :((A->B)->bool)->bool)
                   (\(f :A->B).
                    ((((SETSPEC :(A->B)->bool->(A->B)->bool) (v :A->B))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :(A->B)->((A->B)->bool)->bool)
                          (f :A->B))
                         ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                           (s :A->bool)) (t :B->bool))))
                       (((!) :(A->bool)->bool)
                        (\(x :A).
                         (((!) :(A->bool)->bool)
                          (\(y :A).
                           ((((==>) :bool->bool->bool)
                             ((((/\) :bool->bool->bool)
                               ((((IN) :A->(A->bool)->bool) (x :A))
                                (s :A->bool)))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :A->(A->bool)->bool) (y :A))
                                 (s :A->bool)))
                               ((((=) :B->B->bool) ((f :A->B) (x :A)))
                                ((f :A->B) (y :A))))))
                            ((((=) :A->A->bool) (x :A)) (y :A)))))))))
                     (f :A->B))))))))
              ((((COND :bool->num->num->num)
                 ((((<) :num->num->bool) (n :num)) (m :num)))
                ((NUMERAL :num->num) (_0 :num)))
               ((((DIV) :num->num->num) ((FACT :num->num) (n :num)))
                ((FACT :num->num)
                 ((((-) :num->num->num) (n :num)) (m :num))))))))))))))))) [108]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_INDUCT_STRONG),107;
  (((!) :((A->bool)->bool)->bool)
   (\(s :A->bool).
    (((!) :((B->bool)->bool)->bool)
     (\(t :B->bool).
      (((!) :(num->bool)->bool)
       (\(m :num).
        (((!) :(num->bool)->bool)
         (\(n :num).
          ((((==>) :bool->bool->bool)
            ((FINITE :(A->bool)->bool) (s :A->bool)))
           ((((==>) :bool->bool->bool)
             ((((/\) :bool->bool->bool)
               ((((=) :num->num->bool)
                 ((CARD :(A->bool)->num) (s :A->bool))) (m :num)))
              ((((/\) :bool->bool->bool)
                ((FINITE :(B->bool)->bool) (t :B->bool)))
               ((((=) :num->num->bool)
                 ((CARD :(B->bool)->num) (t :B->bool))) (n :num)))))
            ((((/\) :bool->bool->bool)
              ((FINITE :((A->B)->bool)->bool)
               ((GSPEC :((A->B)->bool)->(A->B)->bool)
                (\(v :A->B).
                 (((?) :((A->B)->bool)->bool)
                  (\(f :A->B).
                   ((((SETSPEC :(A->B)->bool->(A->B)->bool) (v :A->B))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :(A->B)->((A->B)->bool)->bool)
                         (f :A->B))
                        ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                          (s :A->bool)) (t :B->bool))))
                      (((!) :(A->bool)->bool)
                       (\(x :A).
                        (((!) :(A->bool)->bool)
                         (\(y :A).
                          ((((==>) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((((IN) :A->(A->bool)->bool) (x :A))
                               (s :A->bool)))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :A->(A->bool)->bool) (y :A))
                                (s :A->bool)))
                              ((((=) :B->B->bool) ((f :A->B) (x :A)))
                               ((f :A->B) (y :A))))))
                           ((((=) :A->A->bool) (x :A)) (y :A)))))))))
                    (f :A->B))))))))
             ((((=) :num->num->bool)
               ((CARD :((A->B)->bool)->num)
                ((GSPEC :((A->B)->bool)->(A->B)->bool)
                 (\(v :A->B).
                  (((?) :((A->B)->bool)->bool)
                   (\(f :A->B).
                    ((((SETSPEC :(A->B)->bool->(A->B)->bool) (v :A->B))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :(A->B)->((A->B)->bool)->bool)
                          (f :A->B))
                         ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                           (s :A->bool)) (t :B->bool))))
                       (((!) :(A->bool)->bool)
                        (\(x :A).
                         (((!) :(A->bool)->bool)
                          (\(y :A).
                           ((((==>) :bool->bool->bool)
                             ((((/\) :bool->bool->bool)
                               ((((IN) :A->(A->bool)->bool) (x :A))
                                (s :A->bool)))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :A->(A->bool)->bool) (y :A))
                                 (s :A->bool)))
                               ((((=) :B->B->bool) ((f :A->B) (x :A)))
                                ((f :A->B) (y :A))))))
                            ((((=) :A->A->bool) (x :A)) (y :A)))))))))
                     (f :A->B))))))))
              ((((COND :bool->num->num->num)
                 ((((<) :num->num->bool) (n :num)) (m :num)))
                ((NUMERAL :num->num) (_0 :num)))
               ((((DIV) :num->num->num) ((FACT :num->num) (n :num)))
                ((FACT :num->num)
                 ((((-) :num->num->num) (n :num)) (m :num))))))))))))))))) [109]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [RIGHT_FORALL_IMP_THM]),108;
  (((!) :((A->bool)->bool)->bool)
   (\(s :A->bool).
    (((!) :((B->bool)->bool)->bool)
     (\(t :B->bool).
      (((!) :(num->bool)->bool)
       (\(m :num).
        (((!) :(num->bool)->bool)
         (\(n :num).
          ((((==>) :bool->bool->bool)
            ((((/\) :bool->bool->bool)
              ((FINITE :(A->bool)->bool) (s :A->bool)))
             ((((/\) :bool->bool->bool)
               ((((=) :num->num->bool)
                 ((CARD :(A->bool)->num) (s :A->bool))) (m :num)))
              ((((/\) :bool->bool->bool)
                ((FINITE :(B->bool)->bool) (t :B->bool)))
               ((((=) :num->num->bool)
                 ((CARD :(B->bool)->num) (t :B->bool))) (n :num))))))
           ((((/\) :bool->bool->bool)
             ((FINITE :((A->B)->bool)->bool)
              ((GSPEC :((A->B)->bool)->(A->B)->bool)
               (\(v :A->B).
                (((?) :((A->B)->bool)->bool)
                 (\(f :A->B).
                  ((((SETSPEC :(A->B)->bool->(A->B)->bool) (v :A->B))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :(A->B)->((A->B)->bool)->bool) (f :A->B))
                       ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                         (s :A->bool)) (t :B->bool))))
                     (((!) :(A->bool)->bool)
                      (\(x :A).
                       (((!) :(A->bool)->bool)
                        (\(y :A).
                         ((((==>) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             ((((IN) :A->(A->bool)->bool) (x :A))
                              (s :A->bool)))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :A->(A->bool)->bool) (y :A))
                               (s :A->bool)))
                             ((((=) :B->B->bool) ((f :A->B) (x :A)))
                              ((f :A->B) (y :A))))))
                          ((((=) :A->A->bool) (x :A)) (y :A)))))))))
                   (f :A->B))))))))
            ((((=) :num->num->bool)
              ((CARD :((A->B)->bool)->num)
               ((GSPEC :((A->B)->bool)->(A->B)->bool)
                (\(v :A->B).
                 (((?) :((A->B)->bool)->bool)
                  (\(f :A->B).
                   ((((SETSPEC :(A->B)->bool->(A->B)->bool) (v :A->B))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :(A->B)->((A->B)->bool)->bool)
                         (f :A->B))
                        ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                          (s :A->bool)) (t :B->bool))))
                      (((!) :(A->bool)->bool)
                       (\(x :A).
                        (((!) :(A->bool)->bool)
                         (\(y :A).
                          ((((==>) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((((IN) :A->(A->bool)->bool) (x :A))
                               (s :A->bool)))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :A->(A->bool)->bool) (y :A))
                                (s :A->bool)))
                              ((((=) :B->B->bool) ((f :A->B) (x :A)))
                               ((f :A->B) (y :A))))))
                           ((((=) :A->A->bool) (x :A)) (y :A)))))))))
                    (f :A->B))))))))
             ((((COND :bool->num->num->num)
                ((((<) :num->num->bool) (n :num)) (m :num)))
               ((NUMERAL :num->num) (_0 :num)))
              ((((DIV) :num->num->num) ((FACT :num->num) (n :num)))
               ((FACT :num->num)
                ((((-) :num->num->num) (n :num)) (m :num)))))))))))))))) [110]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [IMP_CONJ]),109;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [HAS_SIZE; GSYM CONJ_ASSOC]),110;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* So the actual birthday result.                                            *)
(* ------------------------------------------------------------------------- *)

let HAS_SIZE_DIFF = Miz3_inline.prove
 (`!s t:A->bool m n.
        s SUBSET t /\ s HAS_SIZE m /\ t HAS_SIZE n
        ==> (t DIFF s) HAS_SIZE (n - m)`,
  ("@binding:100/birthday.ml:167:4:HAS_SIZE_DIFF:0", {miz|!(s:A->bool) (t:A->bool) (m:num) (n:num).
    (s:A->bool) SUBSET (t:A->bool) /\
    (s:A->bool) HAS_SIZE (m:num) /\
    (t:A->bool) HAS_SIZE (n:num)
    ==> (t:A->bool) DIFF (s:A->bool) HAS_SIZE (n:num) - (m:num) [1]
proof
  !(t:A->bool) (s:A->bool) (n:num) (m:num).
      (s:A->bool) SUBSET (t:A->bool) /\
      ((FINITE:(A->bool)->bool) (s:A->bool) /\
       (CARD:(A->bool)->num) (s:A->bool) = (m:num)) /\
      (FINITE:(A->bool)->bool) (t:A->bool) /\
      (CARD:(A->bool)->num) (t:A->bool) = (n:num)
      ==> (CARD:(A->bool)->num) ((t:A->bool) DIFF (s:A->bool)) =
          (n:num) - (m:num) [2]
  proof
    let t s be A->bool;
    let n m be num;
    (s:A->bool) SUBSET (t:A->bool)
    ==> ((FINITE:(A->bool)->bool) (s:A->bool) /\
         (CARD:(A->bool)->num) (s:A->bool) = (m:num)) /\
        (FINITE:(A->bool)->bool) (t:A->bool) /\
        (CARD:(A->bool)->num) (t:A->bool) = (n:num)
    ==> (CARD:(A->bool)->num) ((t:A->bool) DIFF (s:A->bool)) =
        (n:num) - (m:num) [3]
    proof
      assume (s:A->bool) SUBSET (t:A->bool) [4];
      (FINITE:(A->bool)->bool) (t:A->bool)
      ==> (CARD:(A->bool)->num) (s:A->bool) = (m:num)
      ==> (FINITE:(A->bool)->bool) (s:A->bool)
      ==> (CARD:(A->bool)->num) (t:A->bool) = (n:num)
      ==> (CARD:(A->bool)->num) ((t:A->bool) DIFF (s:A->bool)) =
          (n:num) - (m:num) [5]
      proof
        assume (FINITE:(A->bool)->bool) (t:A->bool) [6];
        assume (CARD:(A->bool)->num) (s:A->bool) = (m:num) [7];
        assume (FINITE:(A->bool)->bool) (s:A->bool) [8];
        (CARD:(A->bool)->num) ((t:A->bool) DIFF (s:A->bool)) =
        (CARD:(A->bool)->num)
        ((s:A->bool) UNION (t:A->bool) DIFF (s:A->bool)) -
        (CARD:(A->bool)->num) (s:A->bool) [9] by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC
  [CARD_UNION;
  FINITE_DIFF;
  ADD_SUB2;
  SET_RULE (parse_term "s INTER (t DIFF s) = {}")]),4,8,6;
        (t:A->bool) = (s:A->bool) UNION (t:A->bool) DIFF (s:A->bool)
        ==> (CARD:(A->bool)->num) ((t:A->bool) DIFF (s:A->bool)) =
            (CARD:(A->bool)->num) (t:A->bool) -
            (CARD:(A->bool)->num) (s:A->bool) [10]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISCH_THEN (fun th -> GEN_REWRITE_TAC ((o) RAND_CONV ONCE_DEPTH_CONV) [th])),4,8,6,9;
        (CARD:(A->bool)->num) ((t:A->bool) DIFF (s:A->bool)) =
        (CARD:(A->bool)->num) (t:A->bool) -
        (CARD:(A->bool)->num) (s:A->bool) [11]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (FIRST_ASSUM
  ((o) MP_TAC
     (MATCH_MP
        (SET_RULE (parse_term "s SUBSET t ==> t = s UNION (t DIFF s)"))))),4,8,6,10;
        (CARD:(A->bool)->num) ((t:A->bool) DIFF (s:A->bool)) =
        (CARD:(A->bool)->num) (t:A->bool) - (m:num) [12]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (FIRST_X_ASSUM ((o) SUBST_ALL_TAC SYM)),4,8,7,6,11;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISCH_THEN ((o) SUBST_ALL_TAC SYM)),4,8,7,6,12;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT (DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC))),4,5;
  qed
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)),3;
  !(s:A->bool) (t:A->bool) (m:num) (n:num).
      (s:A->bool) SUBSET (t:A->bool) /\
      ((FINITE:(A->bool)->bool) (s:A->bool) /\
       (CARD:(A->bool)->num) (s:A->bool) = (m:num)) /\
      (FINITE:(A->bool)->bool) (t:A->bool) /\
      (CARD:(A->bool)->num) (t:A->bool) = (n:num)
      ==> (CARD:(A->bool)->num) ((t:A->bool) DIFF (s:A->bool)) =
          (n:num) - (m:num) [13]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT GEN_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [HAS_SIZE; FINITE_DIFF]),13;
|miz}));;

let BIRTHDAY_THM = Miz3_inline.prove
 (`!s:A->bool t:B->bool m n.
        s HAS_SIZE m /\ t HAS_SIZE n
        ==> {f | f IN (s --> t) /\
                 ?x y. x IN s /\ y IN s /\ ~(x = y) /\ f(x) = f(y)}
            HAS_SIZE (if m <= n then (n EXP m) - (FACT n) DIV (FACT(n - m))
                      else n EXP m)`,
  ("@binding:100/birthday.ml:181:4:BIRTHDAY_THM:0", {miz|!(s:A->bool) (t:B->bool) (m:num) (n:num).
    (s:A->bool) HAS_SIZE (m:num) /\ (t:B->bool) HAS_SIZE (n:num)
    ==> {(f:A->B) | (f:A->B) IN (s:A->bool) --> (t:B->bool) /\
                    (?(x:A) (y:A).
                         (x:A) IN (s:A->bool) /\
                         (y:A) IN (s:A->bool) /\
                         ~((x:A) = (y:A)) /\
                         (f:A->B) (x:A) = (f:A->B) (y:A))} HAS_SIZE
        (if (m:num) <= (n:num)
         then (n:num) EXP (m:num) -
              (FACT:num->num) (n:num) DIV
              (FACT:num->num) ((n:num) - (m:num))
         else (n:num) EXP (m:num)) [1]
proof
  !(t:B->bool) (s:A->bool) (n:num) (m:num).
      (t:B->bool) HAS_SIZE (n:num)
      ==> (s:A->bool) HAS_SIZE (m:num)
      ==> {(f:A->B) | (f:A->B) IN (s:A->bool) --> (t:B->bool) /\
                      (?(x:A) (y:A).
                           (x:A) IN (s:A->bool) /\
                           (y:A) IN (s:A->bool) /\
                           ~((x:A) = (y:A)) /\
                           (f:A->B) (x:A) = (f:A->B) (y:A))} HAS_SIZE
          (if (m:num) <= (n:num)
           then (n:num) EXP (m:num) -
                (FACT:num->num) (n:num) DIV
                (FACT:num->num) ((n:num) - (m:num))
           else (n:num) EXP (m:num)) [2]
  proof
    let t be B->bool;
    let s be A->bool;
    let n m be num;
    assume (t:B->bool) HAS_SIZE (n:num) [3];
    assume (s:A->bool) HAS_SIZE (m:num) [4];
    {(f:A->B) | (f:A->B) IN (s:A->bool) --> (t:B->bool) /\
                (!(x:A) (y:A).
                     (x:A) IN (s:A->bool) /\
                     (y:A) IN (s:A->bool) /\
                     (f:A->B) (x:A) = (f:A->B) (y:A)
                     ==> (x:A) = (y:A))} SUBSET
    (s:A->bool) --> (t:B->bool) [5]
      by MIZ3_HOL_CONTEXT [""; ""] (SIMP_TAC [SUBSET; IN_ELIM_THM]),4,3;
    ((((/\) :bool->bool->bool)
    ((((SUBSET) :((A->B)->bool)->((A->B)->bool)->bool)
      ((GSPEC :((A->B)->bool)->(A->B)->bool)
       (\(v :A->B).
        (((?) :((A->B)->bool)->bool)
         (\(f :A->B).
          ((((SETSPEC :(A->B)->bool->(A->B)->bool) (v :A->B))
            ((((/\) :bool->bool->bool)
              ((((IN) :(A->B)->((A->B)->bool)->bool) (f :A->B))
               ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                 (s :A->bool)) (t :B->bool))))
             (((!) :(A->bool)->bool)
              (\(x :A).
               (((!) :(A->bool)->bool)
                (\(y :A).
                 ((((==>) :bool->bool->bool)
                   ((((/\) :bool->bool->bool)
                     ((((IN) :A->(A->bool)->bool) (x :A)) (s :A->bool)))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :A->(A->bool)->bool) (y :A))
                       (s :A->bool)))
                     ((((=) :B->B->bool) ((f :A->B) (x :A)))
                      ((f :A->B) (y :A))))))
                  ((((=) :A->A->bool) (x :A)) (y :A))))))))) (f :A->B)))))))
     ((((-->) :(A->bool)->(B->bool)->(A->B)->bool) (s :A->bool))
      (t :B->bool))))
    ((((/\) :bool->bool->bool)
     ((((HAS_SIZE) :((A->B)->bool)->num->bool)
       ((GSPEC :((A->B)->bool)->(A->B)->bool)
        (\(v :A->B).
         (((?) :((A->B)->bool)->bool)
          (\(f :A->B).
           ((((SETSPEC :(A->B)->bool->(A->B)->bool) (v :A->B))
             ((((/\) :bool->bool->bool)
               ((((IN) :(A->B)->((A->B)->bool)->bool) (f :A->B))
                ((((-->) :(A->bool)->(B->bool)->(A->B)->bool)
                  (s :A->bool)) (t :B->bool))))
              (((!) :(A->bool)->bool)
               (\(x :A).
                (((!) :(A->bool)->bool)
                 (\(y :A).
                  ((((==>) :bool->bool->bool)
                    ((((/\) :bool->bool->bool)
                      ((((IN) :A->(A->bool)->bool) (x :A))
                       (s :A->bool)))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :A->(A->bool)->bool) (y :A))
                        (s :A->bool)))
                      ((((=) :B->B->bool) ((f :A->B) (x :A)))
                       ((f :A->B) (y :A))))))
                   ((((=) :A->A->bool) (x :A)) (y :A)))))))))
            (f :A->B)))))))
      ((((COND :bool->num->num->num)
         ((((<) :num->num->bool) (n :num)) (m :num)))
        ((NUMERAL :num->num) (_0 :num)))
       ((((DIV) :num->num->num) ((FACT :num->num) (n :num)))
        ((FACT :num->num) ((((-) :num->num->num) (n :num)) (m :num)))))))
    ((((HAS_SIZE) :((A->B)->bool)->num->bool)
      ((((-->) :(A->bool)->(B->bool)->(A->B)->bool) (s :A->bool))
       (t :B->bool))) ((((EXP) :num->num->num) (n :num)) (m :num))))) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_SIMP_TAC [HAS_SIZE_FUNSPACE_INJECTIVE; HAS_SIZE_FUNSPACE]),4,3,5;
    ((s:A->bool) --> (t:B->bool)) DIFF
    {(f:A->B) | (f:A->B) IN (s:A->bool) --> (t:B->bool) /\
                (!(x:A) (y:A).
                     (x:A) IN (s:A->bool) /\
                     (y:A) IN (s:A->bool) /\
                     (f:A->B) (x:A) = (f:A->B) (y:A)
                     ==> (x:A) = (y:A))} HAS_SIZE
    (n:num) EXP (m:num) -
    (if (n:num) < (m:num)
     then 0
     else (FACT:num->num) (n:num) DIV
          (FACT:num->num) ((n:num) - (m:num))) [7]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MATCH_MP_TAC HAS_SIZE_DIFF),4,3,6;
    ((s:A->bool) --> (t:B->bool)) DIFF
    {(f:A->B) | (f:A->B) IN (s:A->bool) --> (t:B->bool) /\
                (!(x:A) (y:A).
                     (x:A) IN (s:A->bool) /\
                     (y:A) IN (s:A->bool) /\
                     (f:A->B) (x:A) = (f:A->B) (y:A)
                     ==> (x:A) = (y:A))} HAS_SIZE
    (if (m:num) <= (n:num)
     then (n:num) EXP (m:num) -
          (FACT:num->num) (n:num) DIV
          (FACT:num->num) ((n:num) - (m:num))
     else (n:num) EXP (m:num)) [8]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [ARITH_RULE
     (parse_term
        "(if a <= b then x - y else x) = x - (if b < a then 0 else y)")]),4,3,7;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC
  [SET_RULE
     (parse_term
        "{f:A->B | f IN (s --> t) /\\\n              ?x y. x IN s /\\ y IN s /\\ ~(x = y) /\\ f(x) = f(y)} =\n    (s --> t) DIFF\n    {f | f IN (s --> t) /\\\n                 (!x y. x IN s /\\ y IN s /\\ f x = f y ==> x = y)}")]),4,3,8;
qed by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* The usual explicit instantiation.                                         *)
(* ------------------------------------------------------------------------- *)

let FACT_DIV_SIMP = Miz3_inline.prove
 (`!m n. m < n
         ==> (FACT n) DIV (FACT m) = n * FACT(n - 1) DIV FACT(m)`,
  ("@binding:100/birthday.ml:205:4:FACT_DIV_SIMP:0", {miz|!(m:num) (n:num).
    (m:num) < (n:num)
    ==> (FACT:num->num) (n:num) DIV (FACT:num->num) (m:num) =
        (n:num) *
        (FACT:num->num) ((n:num) - 1) DIV (FACT:num->num) (m:num) [1]
proof
  let m be num;
  !(d:num).
      (FACT:num->num) ((m:num) + (SUC:num->num) (d:num)) DIV
      (FACT:num->num) (m:num) =
      ((m:num) + (SUC:num->num) (d:num)) *
      (FACT:num->num) ((m:num) + (d:num)) DIV (FACT:num->num) (m:num) [2]
  proof
    let d be num;
    (FACT:num->num) ((m:num) + (SUC:num->num) (d:num)) =
    ((m:num) + (SUC:num->num) (d:num)) * (FACT:num->num) ((m:num) + (d:num)) [3]
      by REWRITE_TAC [ADD_CLAUSES; FACT];
    (FACT:num->num) ((m:num) + (SUC:num->num) (d:num)) =
    (((m:num) + (SUC:num->num) (d:num)) *
     (FACT:num->num) ((m:num) + (d:num)) DIV (FACT:num->num) (m:num)) *
    (FACT:num->num) (m:num) [4]
      by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [GSYM MULT_ASSOC; GSYM FACT_DIV_MULT; LE_ADD]),3;
    (FACT:num->num) ((m:num) + (SUC:num->num) (d:num)) =
    (((m:num) + (SUC:num->num) (d:num)) *
     (FACT:num->num) ((m:num) + (d:num)) DIV (FACT:num->num) (m:num)) *
    (FACT:num->num) (m:num) +
    0 /\
    0 < (FACT:num->num) (m:num) [5]
      by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FACT_LT; ARITH_RULE (parse_term "x + 0 = x")]),4;
    ?(r:num).
        (FACT:num->num) ((m:num) + (SUC:num->num) (d:num)) =
        (((m:num) + (SUC:num->num) (d:num)) *
         (FACT:num->num) ((m:num) + (d:num)) DIV
         (FACT:num->num) (m:num)) *
        (FACT:num->num) (m:num) +
        (r:num) /\
        (r:num) < (FACT:num->num) (m:num) [6]
      by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "0")),5;
  qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC DIV_UNIQ),6;
  !(d:num).
      (FACT:num->num) ((m:num) + (SUC:num->num) (d:num)) DIV
      (FACT:num->num) (m:num) =
      ((m:num) + (SUC:num->num) (d:num)) *
      (FACT:num->num) (((m:num) + (SUC:num->num) (d:num)) - 1) DIV
      (FACT:num->num) (m:num) [7]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ARITH_RULE (parse_term "(m + SUC d) - 1 = m + d"); ADD_SUB2]),2;
  !(d:num) (n:num).
      (n:num) = (m:num) + (SUC:num->num) (d:num)
      ==> (FACT:num->num) (n:num) DIV (FACT:num->num) (m:num) =
          (n:num) *
          (FACT:num->num) ((n:num) - 1) DIV (FACT:num->num) (m:num) [8]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [LEFT_FORALL_IMP_THM; EXISTS_REFL]),7;
  !(n:num) (d:num).
      (n:num) = (m:num) + (SUC:num->num) (d:num)
      ==> (FACT:num->num) (n:num) DIV (FACT:num->num) (m:num) =
          (n:num) *
          (FACT:num->num) ((n:num) - 1) DIV (FACT:num->num) (m:num) [9]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC [SWAP_FORALL_THM]),8;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [LT_EXISTS; LEFT_IMP_EXISTS_THM]),9;
|miz}));;

let BIRTHDAY_THM_EXPLICIT = Miz3_inline.prove
 (`!s t. s HAS_SIZE 23 /\ t HAS_SIZE 365
         ==> 2 * CARD {f | f IN (s --> t) /\
                           ?x y. x IN s /\ y IN s /\ ~(x = y) /\ f(x) = f(y)}
             >= CARD (s --> t)`,
  ("@binding:100/birthday.ml:218:4:BIRTHDAY_THM_EXPLICIT:0", {miz|!(s:?144075->bool) (t:?144071->bool).
    (s:?144075->bool) HAS_SIZE 23 /\ (t:?144071->bool) HAS_SIZE 365
    ==> 2 *
        (CARD:((?144075->?144071)->bool)->num)
        {(f:?144075->?144071) | (f:?144075->?144071) IN
                                (s:?144075->bool) --> (t:?144071->bool) /\
                                (?(x:?144075) (y:?144075).
                                     (x:?144075) IN (s:?144075->bool) /\
                                     (y:?144075) IN (s:?144075->bool) /\
                                     ~((x:?144075) = (y:?144075)) /\
                                     (f:?144075->?144071) (x:?144075) =
                                     (f:?144075->?144071) (y:?144075))} >=
        (CARD:((?144075->?144071)->bool)->num)
        ((s:?144075->bool) --> (t:?144071->bool)) [1]
proof
  let s be ?144075->bool;
  let t be ?144071->bool;
  (s:?144075->bool) HAS_SIZE 23 /\ (t:?144071->bool) HAS_SIZE 365
  ==> 2 *
      (CARD:((?144075->?144071)->bool)->num)
      {(f:?144075->?144071) | (f:?144075->?144071) IN
                              (s:?144075->bool) --> (t:?144071->bool) /\
                              (?(x:?144075) (y:?144075).
                                   (x:?144075) IN (s:?144075->bool) /\
                                   (y:?144075) IN (s:?144075->bool) /\
                                   ~((x:?144075) = (y:?144075)) /\
                                   (f:?144075->?144071) (x:?144075) =
                                   (f:?144075->?144071) (y:?144075))} >=
      (CARD:((?144075->?144071)->bool)->num)
      ((s:?144075->bool) --> (t:?144071->bool)) [2]
  proof
    assume (s:?144075->bool) HAS_SIZE 23 /\
           (t:?144071->bool) HAS_SIZE 365 [3];
    ((((==>) :bool->bool->bool)
    ((((=) :num->num->bool)
    ((CARD :((?144075->?144071)->bool)->num)
    ((GSPEC :((?144075->?144071)->bool)->(?144075->?144071)->bool)
    (\(v :?144075->?144071).
    (((?) :((?144075->?144071)->bool)->bool)
    (\(f :?144075->?144071).
    ((((SETSPEC :(?144075->?144071)->bool->(?144075->?144071)->bool)
      (v :?144075->?144071))
     ((((/\) :bool->bool->bool)
       ((((IN) :(?144075->?144071)->((?144075->?144071)->bool)->bool)
         (f :?144075->?144071))
        ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
          (s :?144075->bool)) (t :?144071->bool))))
      (((?) :(?144075->bool)->bool)
       (\(x :?144075).
        (((?) :(?144075->bool)->bool)
         (\(y :?144075).
          ((((/\) :bool->bool->bool)
            ((((IN) :?144075->(?144075->bool)->bool) (x :?144075))
             (s :?144075->bool)))
           ((((/\) :bool->bool->bool)
             ((((IN) :?144075->(?144075->bool)->bool) (y :?144075))
              (s :?144075->bool)))
            ((((/\) :bool->bool->bool)
              (((~) :bool->bool)
               ((((=) :?144075->?144075->bool) (x :?144075))
                (y :?144075))))
             ((((=) :?144071->?144071->bool)
               ((f :?144075->?144071) (x :?144075)))
              ((f :?144075->?144071) (y :?144075))))))))))))
    (f :?144075->?144071))))))))
    ((((-) :num->num->num)
    ((((EXP) :num->num->num)
    ((NUMERAL :num->num)
    ((BIT1 :num->num)
    ((BIT0 :num->num)
    ((BIT1 :num->num)
     ((BIT1 :num->num)
      ((BIT0 :num->num)
       ((BIT1 :num->num)
        ((BIT1 :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
    ((NUMERAL :num->num)
    ((BIT1 :num->num)
    ((BIT1 :num->num)
    ((BIT1 :num->num) ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
    ((((*) :num->num->num)
    ((NUMERAL :num->num)
    ((BIT1 :num->num)
    ((BIT0 :num->num)
    ((BIT1 :num->num)
    ((BIT1 :num->num)
     ((BIT0 :num->num)
      ((BIT1 :num->num)
       ((BIT1 :num->num)
        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
    ((((*) :num->num->num)
    ((NUMERAL :num->num)
    ((BIT0 :num->num)
    ((BIT0 :num->num)
    ((BIT1 :num->num)
     ((BIT1 :num->num)
      ((BIT0 :num->num)
       ((BIT1 :num->num)
        ((BIT1 :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
    ((((*) :num->num->num)
    ((NUMERAL :num->num)
    ((BIT1 :num->num)
    ((BIT1 :num->num)
     ((BIT0 :num->num)
      ((BIT1 :num->num)
       ((BIT0 :num->num)
        ((BIT1 :num->num)
         ((BIT1 :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
    ((((*) :num->num->num)
    ((NUMERAL :num->num)
    ((BIT0 :num->num)
     ((BIT1 :num->num)
      ((BIT0 :num->num)
       ((BIT1 :num->num)
        ((BIT0 :num->num)
         ((BIT1 :num->num)
          ((BIT1 :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
    ((((*) :num->num->num)
    ((NUMERAL :num->num)
     ((BIT1 :num->num)
      ((BIT0 :num->num)
       ((BIT0 :num->num)
        ((BIT1 :num->num)
         ((BIT0 :num->num)
          ((BIT1 :num->num)
           ((BIT1 :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
    ((((*) :num->num->num)
     ((NUMERAL :num->num)
      ((BIT0 :num->num)
       ((BIT0 :num->num)
        ((BIT0 :num->num)
         ((BIT1 :num->num)
          ((BIT0 :num->num)
           ((BIT1 :num->num)
            ((BIT1 :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
    ((((*) :num->num->num)
      ((NUMERAL :num->num)
       ((BIT1 :num->num)
        ((BIT1 :num->num)
         ((BIT1 :num->num)
          ((BIT0 :num->num)
           ((BIT0 :num->num)
            ((BIT1 :num->num)
             ((BIT1 :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
     ((((*) :num->num->num)
       ((NUMERAL :num->num)
        ((BIT0 :num->num)
         ((BIT1 :num->num)
          ((BIT1 :num->num)
           ((BIT0 :num->num)
            ((BIT0 :num->num)
             ((BIT1 :num->num)
              ((BIT1 :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
      ((((*) :num->num->num)
        ((NUMERAL :num->num)
         ((BIT1 :num->num)
          ((BIT0 :num->num)
           ((BIT1 :num->num)
            ((BIT0 :num->num)
             ((BIT0 :num->num)
              ((BIT1 :num->num)
               ((BIT1 :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
       ((((*) :num->num->num)
         ((NUMERAL :num->num)
          ((BIT0 :num->num)
           ((BIT0 :num->num)
            ((BIT1 :num->num)
             ((BIT0 :num->num)
              ((BIT0 :num->num)
               ((BIT1 :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
        ((((*) :num->num->num)
          ((NUMERAL :num->num)
           ((BIT1 :num->num)
            ((BIT1 :num->num)
             ((BIT0 :num->num)
              ((BIT0 :num->num)
               ((BIT0 :num->num)
                ((BIT1 :num->num)
                 ((BIT1 :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
         ((((*) :num->num->num)
           ((NUMERAL :num->num)
            ((BIT0 :num->num)
             ((BIT1 :num->num)
              ((BIT0 :num->num)
               ((BIT0 :num->num)
                ((BIT0 :num->num)
                 ((BIT1 :num->num)
                  ((BIT1 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
          ((((*) :num->num->num)
            ((NUMERAL :num->num)
             ((BIT1 :num->num)
              ((BIT0 :num->num)
               ((BIT0 :num->num)
                ((BIT0 :num->num)
                 ((BIT0 :num->num)
                  ((BIT1 :num->num)
                   ((BIT1 :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
           ((((*) :num->num->num)
             ((NUMERAL :num->num)
              ((BIT0 :num->num)
               ((BIT0 :num->num)
                ((BIT0 :num->num)
                 ((BIT0 :num->num)
                  ((BIT0 :num->num)
                   ((BIT1 :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
            ((((*) :num->num->num)
              ((NUMERAL :num->num)
               ((BIT1 :num->num)
                ((BIT1 :num->num)
                 ((BIT1 :num->num)
                  ((BIT1 :num->num)
                   ((BIT1 :num->num)
                    ((BIT0 :num->num)
                     ((BIT1 :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
             ((((*) :num->num->num)
               ((NUMERAL :num->num)
                ((BIT0 :num->num)
                 ((BIT1 :num->num)
                  ((BIT1 :num->num)
                   ((BIT1 :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num)
                      ((BIT1 :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
              ((((*) :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT1 :num->num)
                  ((BIT0 :num->num)
                   ((BIT1 :num->num)
                    ((BIT1 :num->num)
                     ((BIT1 :num->num)
                      ((BIT0 :num->num)
                       ((BIT1 :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
               ((((*) :num->num->num)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num)
                   ((BIT0 :num->num)
                    ((BIT1 :num->num)
                     ((BIT1 :num->num)
                      ((BIT1 :num->num)
                       ((BIT0 :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num))))))))))))
                ((((*) :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num)
                      ((BIT1 :num->num)
                       ((BIT1 :num->num)
                        ((BIT0 :num->num)
                         ((BIT1 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num))))))))))))
                 ((((*) :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num)
                     ((BIT1 :num->num)
                      ((BIT0 :num->num)
                       ((BIT1 :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))))))))
                  ((((*) :num->num->num)
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num)
                      ((BIT0 :num->num)
                       ((BIT0 :num->num)
                        ((BIT1 :num->num)
                         ((BIT1 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))))))))
                   ((((*) :num->num->num)
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num)
                       ((BIT0 :num->num)
                        ((BIT0 :num->num)
                         ((BIT1 :num->num)
                          ((BIT1 :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))))))))
                    ((((*) :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num)
                        ((BIT1 :num->num)
                         ((BIT1 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))))))))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))))))))))))))))))))))))
    ((((==>) :bool->bool->bool)
    ((FINITE :((?144075->?144071)->bool)->bool)
    ((GSPEC :((?144075->?144071)->bool)->(?144075->?144071)->bool)
    (\(v :?144075->?144071).
    (((?) :((?144075->?144071)->bool)->bool)
    (\(f :?144075->?144071).
    ((((SETSPEC :(?144075->?144071)->bool->(?144075->?144071)->bool)
     (v :?144075->?144071))
    ((((/\) :bool->bool->bool)
      ((((IN) :(?144075->?144071)->((?144075->?144071)->bool)->bool)
        (f :?144075->?144071))
       ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
         (s :?144075->bool)) (t :?144071->bool))))
     (((?) :(?144075->bool)->bool)
      (\(x :?144075).
       (((?) :(?144075->bool)->bool)
        (\(y :?144075).
         ((((/\) :bool->bool->bool)
           ((((IN) :?144075->(?144075->bool)->bool) (x :?144075))
            (s :?144075->bool)))
          ((((/\) :bool->bool->bool)
            ((((IN) :?144075->(?144075->bool)->bool) (y :?144075))
             (s :?144075->bool)))
           ((((/\) :bool->bool->bool)
             (((~) :bool->bool)
              ((((=) :?144075->?144075->bool) (x :?144075))
               (y :?144075))))
            ((((=) :?144071->?144071->bool)
              ((f :?144075->?144071) (x :?144075)))
             ((f :?144075->?144071) (y :?144075))))))))))))
    (f :?144075->?144071))))))))
    ((((==>) :bool->bool->bool)
    ((((=) :num->num->bool)
    ((CARD :((?144075->?144071)->bool)->num)
    ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
    (s :?144075->bool)) (t :?144071->bool))))
    ((((EXP) :num->num->num)
    ((NUMERAL :num->num)
    ((BIT1 :num->num)
    ((BIT0 :num->num)
    ((BIT1 :num->num)
     ((BIT1 :num->num)
      ((BIT0 :num->num)
       ((BIT1 :num->num)
        ((BIT1 :num->num)
         ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
    ((NUMERAL :num->num)
    ((BIT1 :num->num)
    ((BIT1 :num->num)
    ((BIT1 :num->num) ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))
    ((((==>) :bool->bool->bool)
    ((FINITE :((?144075->?144071)->bool)->bool)
    ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
    (s :?144075->bool)) (t :?144071->bool))))
    ((((>=) :num->num->bool)
    ((((*) :num->num->num)
    ((NUMERAL :num->num) ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
    ((CARD :((?144075->?144071)->bool)->num)
    ((GSPEC :((?144075->?144071)->bool)->(?144075->?144071)->bool)
    (\(v :?144075->?144071).
    (((?) :((?144075->?144071)->bool)->bool)
     (\(f :?144075->?144071).
      ((((SETSPEC :(?144075->?144071)->bool->(?144075->?144071)->bool)
         (v :?144075->?144071))
        ((((/\) :bool->bool->bool)
          ((((IN) :(?144075->?144071)->((?144075->?144071)->bool)->bool)
            (f :?144075->?144071))
           ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
             (s :?144075->bool)) (t :?144071->bool))))
         (((?) :(?144075->bool)->bool)
          (\(x :?144075).
           (((?) :(?144075->bool)->bool)
            (\(y :?144075).
             ((((/\) :bool->bool->bool)
               ((((IN) :?144075->(?144075->bool)->bool) (x :?144075))
                (s :?144075->bool)))
              ((((/\) :bool->bool->bool)
                ((((IN) :?144075->(?144075->bool)->bool) (y :?144075))
                 (s :?144075->bool)))
               ((((/\) :bool->bool->bool)
                 (((~) :bool->bool)
                  ((((=) :?144075->?144075->bool) (x :?144075))
                   (y :?144075))))
                ((((=) :?144071->?144071->bool)
                  ((f :?144075->?144071) (x :?144075)))
                 ((f :?144075->?144071) (y :?144075))))))))))))
       (f :?144075->?144071)))))))))
    ((CARD :((?144075->?144071)->bool)->num)
    ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
    (s :?144075->bool)) (t :?144071->bool)))))))) [4]
    proof
      assume (CARD:((?144075->?144071)->bool)->num)
             {(f:?144075->?144071) | (f:?144075->?144071) IN
                                     (s:?144075->bool) -->
                                     (t:?144071->bool) /\
                                     (?(x:?144075) (y:?144075).
                                          (x:?144075) IN
                                          (s:?144075->bool) /\
                                          (y:?144075) IN
                                          (s:?144075->bool) /\
                                          ~((x:?144075) = (y:?144075)) /\
                                          (f:?144075->?144071)
                                          (x:?144075) =
                                          (f:?144075->?144071)
                                          (y:?144075))} =
             365 EXP 23 -
             365 *
             364 *
             363 *
             362 *
             361 *
             360 *
             359 *
             358 *
             357 *
             356 *
             355 *
             354 *
             353 *
             352 *
             351 *
             350 *
             349 *
             348 *
             347 *
             346 *
             345 *
             344 *
             343 *
             1 [5];
      assume (FINITE:((?144075->?144071)->bool)->bool)
             {(f:?144075->?144071) | (f:?144075->?144071) IN
                                     (s:?144075->bool) -->
                                     (t:?144071->bool) /\
                                     (?(x:?144075) (y:?144075).
                                          (x:?144075) IN
                                          (s:?144075->bool) /\
                                          (y:?144075) IN
                                          (s:?144075->bool) /\
                                          ~((x:?144075) = (y:?144075)) /\
                                          (f:?144075->?144071)
                                          (x:?144075) =
                                          (f:?144075->?144071)
                                          (y:?144075))} [6];
      assume (CARD:((?144075->?144071)->bool)->num)
             ((s:?144075->bool) --> (t:?144071->bool)) =
             365 EXP 23 [7];
      assume (FINITE:((?144075->?144071)->bool)->bool)
             ((s:?144075->bool) --> (t:?144071->bool)) [8];
      2 *
      (365 EXP 23 -
       365 *
       364 *
       363 *
       362 *
       361 *
       360 *
       359 *
       358 *
       357 *
       356 *
       355 *
       354 *
       353 *
       352 *
       351 *
       350 *
       349 *
       348 *
       347 *
       346 *
       345 *
       344 *
       343 *
       1) >=
      365 EXP 23 [9]
        by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (CONV_TAC NUM_REDUCE_CONV),3,8,7,6,5;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),3,8,7,6,5,9;
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((FINITE :((?144075->?144071)->bool)->bool)
         ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
           (s :?144075->bool)) (t :?144071->bool))))
       ((((=) :num->num->bool)
         ((CARD :((?144075->?144071)->bool)->num)
          ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
            (s :?144075->bool)) (t :?144071->bool))))
        ((((EXP) :num->num->num)
          ((NUMERAL :num->num)
           ((BIT1 :num->num)
            ((BIT0 :num->num)
             ((BIT1 :num->num)
              ((BIT1 :num->num)
               ((BIT0 :num->num)
                ((BIT1 :num->num)
                 ((BIT1 :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
         ((NUMERAL :num->num)
          ((BIT1 :num->num)
           ((BIT1 :num->num)
            ((BIT1 :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
     ((((==>) :bool->bool->bool)
       ((((/\) :bool->bool->bool)
         ((FINITE :((?144075->?144071)->bool)->bool)
          ((GSPEC :((?144075->?144071)->bool)->(?144075->?144071)->bool)
           (\(v :?144075->?144071).
            (((?) :((?144075->?144071)->bool)->bool)
             (\(f :?144075->?144071).
              ((((SETSPEC :(?144075->?144071)->bool->(?144075->?144071)->bool)
                 (v :?144075->?144071))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(?144075->?144071)->((?144075->?144071)->bool)->bool)
                    (f :?144075->?144071))
                   ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
                     (s :?144075->bool)) (t :?144071->bool))))
                 (((?) :(?144075->bool)->bool)
                  (\(x :?144075).
                   (((?) :(?144075->bool)->bool)
                    (\(y :?144075).
                     ((((/\) :bool->bool->bool)
                       ((((IN) :?144075->(?144075->bool)->bool)
                         (x :?144075)) (s :?144075->bool)))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :?144075->(?144075->bool)->bool)
                          (y :?144075)) (s :?144075->bool)))
                       ((((/\) :bool->bool->bool)
                         (((~) :bool->bool)
                          ((((=) :?144075->?144075->bool) (x :?144075))
                           (y :?144075))))
                        ((((=) :?144071->?144071->bool)
                          ((f :?144075->?144071) (x :?144075)))
                         ((f :?144075->?144071) (y :?144075))))))))))))
               (f :?144075->?144071))))))))
        ((((=) :num->num->bool)
          ((CARD :((?144075->?144071)->bool)->num)
           ((GSPEC :((?144075->?144071)->bool)->(?144075->?144071)->bool)
            (\(v :?144075->?144071).
             (((?) :((?144075->?144071)->bool)->bool)
              (\(f :?144075->?144071).
               ((((SETSPEC :(?144075->?144071)->bool->(?144075->?144071)->bool)
                  (v :?144075->?144071))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(?144075->?144071)->((?144075->?144071)->bool)->bool)
                     (f :?144075->?144071))
                    ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
                      (s :?144075->bool)) (t :?144071->bool))))
                  (((?) :(?144075->bool)->bool)
                   (\(x :?144075).
                    (((?) :(?144075->bool)->bool)
                     (\(y :?144075).
                      ((((/\) :bool->bool->bool)
                        ((((IN) :?144075->(?144075->bool)->bool)
                          (x :?144075)) (s :?144075->bool)))
                       ((((/\) :bool->bool->bool)
                         ((((IN) :?144075->(?144075->bool)->bool)
                           (y :?144075)) (s :?144075->bool)))
                        ((((/\) :bool->bool->bool)
                          (((~) :bool->bool)
                           ((((=) :?144075->?144075->bool)
                             (x :?144075)) (y :?144075))))
                         ((((=) :?144071->?144071->bool)
                           ((f :?144075->?144071) (x :?144075)))
                          ((f :?144075->?144071) (y :?144075))))))))))))
                (f :?144075->?144071))))))))
         ((((-) :num->num->num)
           ((((EXP) :num->num->num)
             ((NUMERAL :num->num)
              ((BIT1 :num->num)
               ((BIT0 :num->num)
                ((BIT1 :num->num)
                 ((BIT1 :num->num)
                  ((BIT0 :num->num)
                   ((BIT1 :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
            ((NUMERAL :num->num)
             ((BIT1 :num->num)
              ((BIT1 :num->num)
               ((BIT1 :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
          ((((*) :num->num->num)
            ((NUMERAL :num->num)
             ((BIT1 :num->num)
              ((BIT0 :num->num)
               ((BIT1 :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num)
                  ((BIT1 :num->num)
                   ((BIT1 :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
           ((((*) :num->num->num)
             ((NUMERAL :num->num)
              ((BIT0 :num->num)
               ((BIT0 :num->num)
                ((BIT1 :num->num)
                 ((BIT1 :num->num)
                  ((BIT0 :num->num)
                   ((BIT1 :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
            ((((*) :num->num->num)
              ((NUMERAL :num->num)
               ((BIT1 :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num)
                  ((BIT1 :num->num)
                   ((BIT0 :num->num)
                    ((BIT1 :num->num)
                     ((BIT1 :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
             ((((*) :num->num->num)
               ((NUMERAL :num->num)
                ((BIT0 :num->num)
                 ((BIT1 :num->num)
                  ((BIT0 :num->num)
                   ((BIT1 :num->num)
                    ((BIT0 :num->num)
                     ((BIT1 :num->num)
                      ((BIT1 :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
              ((((*) :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT1 :num->num)
                  ((BIT0 :num->num)
                   ((BIT0 :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num)
                      ((BIT1 :num->num)
                       ((BIT1 :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
               ((((*) :num->num->num)
                 ((NUMERAL :num->num)
                  ((BIT0 :num->num)
                   ((BIT0 :num->num)
                    ((BIT0 :num->num)
                     ((BIT1 :num->num)
                      ((BIT0 :num->num)
                       ((BIT1 :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num))))))))))))
                ((((*) :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT1 :num->num)
                    ((BIT1 :num->num)
                     ((BIT1 :num->num)
                      ((BIT0 :num->num)
                       ((BIT0 :num->num)
                        ((BIT1 :num->num)
                         ((BIT1 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num))))))))))))
                 ((((*) :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT0 :num->num)
                     ((BIT1 :num->num)
                      ((BIT1 :num->num)
                       ((BIT0 :num->num)
                        ((BIT0 :num->num)
                         ((BIT1 :num->num)
                          ((BIT1 :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))))))))
                  ((((*) :num->num->num)
                    ((NUMERAL :num->num)
                     ((BIT1 :num->num)
                      ((BIT0 :num->num)
                       ((BIT1 :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num)
                           ((BIT1 :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))))))))
                   ((((*) :num->num->num)
                     ((NUMERAL :num->num)
                      ((BIT0 :num->num)
                       ((BIT0 :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))))))))
                    ((((*) :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))))))))
                     ((((*) :num->num->num)
                       ((NUMERAL :num->num)
                        ((BIT0 :num->num)
                         ((BIT1 :num->num)
                          ((BIT0 :num->num)
                           ((BIT0 :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))))))))
                      ((((*) :num->num->num)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num)
                          ((BIT0 :num->num)
                           ((BIT0 :num->num)
                            ((BIT0 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))))))))
                       ((((*) :num->num->num)
                         ((NUMERAL :num->num)
                          ((BIT0 :num->num)
                           ((BIT0 :num->num)
                            ((BIT0 :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))))))))
                        ((((*) :num->num->num)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))))))))
                         ((((*) :num->num->num)
                           ((NUMERAL :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))))))))
                          ((((*) :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num)
                                 ((BIT1 :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))))))))
                           ((((*) :num->num->num)
                             ((NUMERAL :num->num)
                              ((BIT0 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num)
                                 ((BIT1 :num->num)
                                  ((BIT1 :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num)
                                     ((BIT0 :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))))))))
                            ((((*) :num->num->num)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num)
                                   ((BIT1 :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num)
                                      ((BIT0 :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))))))))
                             ((((*) :num->num->num)
                               ((NUMERAL :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num)
                                    ((BIT1 :num->num)
                                     ((BIT0 :num->num)
                                      ((BIT1 :num->num)
                                       ((BIT0 :num->num)
                                        ((BIT1 :num->num) (_0 :num))))))))))))
                              ((((*) :num->num->num)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num)
                                     ((BIT1 :num->num)
                                      ((BIT0 :num->num)
                                       ((BIT1 :num->num)
                                        ((BIT0 :num->num)
                                         ((BIT1 :num->num) (_0 :num))))))))))))
                               ((((*) :num->num->num)
                                 ((NUMERAL :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num)
                                      ((BIT1 :num->num)
                                       ((BIT0 :num->num)
                                        ((BIT1 :num->num)
                                         ((BIT0 :num->num)
                                          ((BIT1 :num->num) (_0 :num))))))))))))
                                ((((*) :num->num->num)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num)
                                    ((BIT1 :num->num)
                                     ((BIT1 :num->num)
                                      ((BIT0 :num->num)
                                       ((BIT1 :num->num)
                                        ((BIT0 :num->num)
                                         ((BIT1 :num->num)
                                          ((BIT0 :num->num)
                                           ((BIT1 :num->num) (_0 :num))))))))))))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))))))))))))))))))))))))))
      ((((>=) :num->num->bool)
        ((((*) :num->num->num)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
         ((CARD :((?144075->?144071)->bool)->num)
          ((GSPEC :((?144075->?144071)->bool)->(?144075->?144071)->bool)
           (\(v :?144075->?144071).
            (((?) :((?144075->?144071)->bool)->bool)
             (\(f :?144075->?144071).
              ((((SETSPEC :(?144075->?144071)->bool->(?144075->?144071)->bool)
                 (v :?144075->?144071))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(?144075->?144071)->((?144075->?144071)->bool)->bool)
                    (f :?144075->?144071))
                   ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
                     (s :?144075->bool)) (t :?144071->bool))))
                 (((?) :(?144075->bool)->bool)
                  (\(x :?144075).
                   (((?) :(?144075->bool)->bool)
                    (\(y :?144075).
                     ((((/\) :bool->bool->bool)
                       ((((IN) :?144075->(?144075->bool)->bool)
                         (x :?144075)) (s :?144075->bool)))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :?144075->(?144075->bool)->bool)
                          (y :?144075)) (s :?144075->bool)))
                       ((((/\) :bool->bool->bool)
                         (((~) :bool->bool)
                          ((((=) :?144075->?144075->bool) (x :?144075))
                           (y :?144075))))
                        ((((=) :?144071->?144071->bool)
                          ((f :?144075->?144071) (x :?144075)))
                         ((f :?144075->?144071) (y :?144075))))))))))))
               (f :?144075->?144071)))))))))
       ((CARD :((?144075->?144071)->bool)->num)
        ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
          (s :?144075->bool)) (t :?144071->bool)))))) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REPEAT STRIP_TAC),3,4;
    ((((==>) :bool->bool->bool)
      ((((HAS_SIZE) :((?144075->?144071)->bool)->num->bool)
        ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
          (s :?144075->bool)) (t :?144071->bool)))
       ((((EXP) :num->num->num)
         ((NUMERAL :num->num)
          ((BIT1 :num->num)
           ((BIT0 :num->num)
            ((BIT1 :num->num)
             ((BIT1 :num->num)
              ((BIT0 :num->num)
               ((BIT1 :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
        ((NUMERAL :num->num)
         ((BIT1 :num->num)
          ((BIT1 :num->num)
           ((BIT1 :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))
     ((((==>) :bool->bool->bool)
       ((((HAS_SIZE) :((?144075->?144071)->bool)->num->bool)
         ((GSPEC :((?144075->?144071)->bool)->(?144075->?144071)->bool)
          (\(v :?144075->?144071).
           (((?) :((?144075->?144071)->bool)->bool)
            (\(f :?144075->?144071).
             ((((SETSPEC :(?144075->?144071)->bool->(?144075->?144071)->bool)
                (v :?144075->?144071))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(?144075->?144071)->((?144075->?144071)->bool)->bool)
                   (f :?144075->?144071))
                  ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
                    (s :?144075->bool)) (t :?144071->bool))))
                (((?) :(?144075->bool)->bool)
                 (\(x :?144075).
                  (((?) :(?144075->bool)->bool)
                   (\(y :?144075).
                    ((((/\) :bool->bool->bool)
                      ((((IN) :?144075->(?144075->bool)->bool)
                        (x :?144075)) (s :?144075->bool)))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :?144075->(?144075->bool)->bool)
                         (y :?144075)) (s :?144075->bool)))
                      ((((/\) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((=) :?144075->?144075->bool) (x :?144075))
                          (y :?144075))))
                       ((((=) :?144071->?144071->bool)
                         ((f :?144075->?144071) (x :?144075)))
                        ((f :?144075->?144071) (y :?144075))))))))))))
              (f :?144075->?144071)))))))
        ((((-) :num->num->num)
          ((((EXP) :num->num->num)
            ((NUMERAL :num->num)
             ((BIT1 :num->num)
              ((BIT0 :num->num)
               ((BIT1 :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num)
                  ((BIT1 :num->num)
                   ((BIT1 :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
           ((NUMERAL :num->num)
            ((BIT1 :num->num)
             ((BIT1 :num->num)
              ((BIT1 :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
         ((((*) :num->num->num)
           ((NUMERAL :num->num)
            ((BIT1 :num->num)
             ((BIT0 :num->num)
              ((BIT1 :num->num)
               ((BIT1 :num->num)
                ((BIT0 :num->num)
                 ((BIT1 :num->num)
                  ((BIT1 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
          ((((*) :num->num->num)
            ((NUMERAL :num->num)
             ((BIT0 :num->num)
              ((BIT0 :num->num)
               ((BIT1 :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num)
                  ((BIT1 :num->num)
                   ((BIT1 :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
           ((((*) :num->num->num)
             ((NUMERAL :num->num)
              ((BIT1 :num->num)
               ((BIT1 :num->num)
                ((BIT0 :num->num)
                 ((BIT1 :num->num)
                  ((BIT0 :num->num)
                   ((BIT1 :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
            ((((*) :num->num->num)
              ((NUMERAL :num->num)
               ((BIT0 :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num)
                  ((BIT1 :num->num)
                   ((BIT0 :num->num)
                    ((BIT1 :num->num)
                     ((BIT1 :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
             ((((*) :num->num->num)
               ((NUMERAL :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num)
                  ((BIT0 :num->num)
                   ((BIT1 :num->num)
                    ((BIT0 :num->num)
                     ((BIT1 :num->num)
                      ((BIT1 :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
              ((((*) :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num)
                  ((BIT0 :num->num)
                   ((BIT0 :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num)
                      ((BIT1 :num->num)
                       ((BIT1 :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
               ((((*) :num->num->num)
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num)
                   ((BIT1 :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num)
                      ((BIT0 :num->num)
                       ((BIT1 :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num))))))))))))
                ((((*) :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num)
                    ((BIT1 :num->num)
                     ((BIT1 :num->num)
                      ((BIT0 :num->num)
                       ((BIT0 :num->num)
                        ((BIT1 :num->num)
                         ((BIT1 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num))))))))))))
                 ((((*) :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num)
                      ((BIT1 :num->num)
                       ((BIT0 :num->num)
                        ((BIT0 :num->num)
                         ((BIT1 :num->num)
                          ((BIT1 :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))))))))
                  ((((*) :num->num->num)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num)
                      ((BIT0 :num->num)
                       ((BIT1 :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num)
                           ((BIT1 :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))))))))
                   ((((*) :num->num->num)
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num)
                       ((BIT1 :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))))))))
                    ((((*) :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))))))))
                     ((((*) :num->num->num)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT0 :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))))))))
                      ((((*) :num->num->num)
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT0 :num->num)
                            ((BIT0 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))))))))
                       ((((*) :num->num->num)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))))))))
                        ((((*) :num->num->num)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))))))))
                         ((((*) :num->num->num)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))))))))
                          ((((*) :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num)
                                 ((BIT1 :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))))))))
                           ((((*) :num->num->num)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num)
                                  ((BIT1 :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num)
                                     ((BIT0 :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))))))))
                            ((((*) :num->num->num)
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num)
                                   ((BIT1 :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num)
                                      ((BIT0 :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))))))))
                             ((((*) :num->num->num)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num)
                                    ((BIT1 :num->num)
                                     ((BIT0 :num->num)
                                      ((BIT1 :num->num)
                                       ((BIT0 :num->num)
                                        ((BIT1 :num->num) (_0 :num))))))))))))
                              ((((*) :num->num->num)
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num)
                                     ((BIT1 :num->num)
                                      ((BIT0 :num->num)
                                       ((BIT1 :num->num)
                                        ((BIT0 :num->num)
                                         ((BIT1 :num->num) (_0 :num))))))))))))
                               ((((*) :num->num->num)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num)
                                   ((BIT1 :num->num)
                                    ((BIT1 :num->num)
                                     ((BIT0 :num->num)
                                      ((BIT1 :num->num)
                                       ((BIT0 :num->num)
                                        ((BIT1 :num->num)
                                         ((BIT0 :num->num)
                                          ((BIT1 :num->num) (_0 :num))))))))))))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))))))))))))))))))))))))))
      ((((>=) :num->num->bool)
        ((((*) :num->num->num)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
         ((CARD :((?144075->?144071)->bool)->num)
          ((GSPEC :((?144075->?144071)->bool)->(?144075->?144071)->bool)
           (\(v :?144075->?144071).
            (((?) :((?144075->?144071)->bool)->bool)
             (\(f :?144075->?144071).
              ((((SETSPEC :(?144075->?144071)->bool->(?144075->?144071)->bool)
                 (v :?144075->?144071))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(?144075->?144071)->((?144075->?144071)->bool)->bool)
                    (f :?144075->?144071))
                   ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
                     (s :?144075->bool)) (t :?144071->bool))))
                 (((?) :(?144075->bool)->bool)
                  (\(x :?144075).
                   (((?) :(?144075->bool)->bool)
                    (\(y :?144075).
                     ((((/\) :bool->bool->bool)
                       ((((IN) :?144075->(?144075->bool)->bool)
                         (x :?144075)) (s :?144075->bool)))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :?144075->(?144075->bool)->bool)
                          (y :?144075)) (s :?144075->bool)))
                       ((((/\) :bool->bool->bool)
                         (((~) :bool->bool)
                          ((((=) :?144075->?144075->bool) (x :?144075))
                           (y :?144075))))
                        ((((=) :?144071->?144071->bool)
                          ((f :?144075->?144071) (x :?144075)))
                         ((f :?144075->?144071) (y :?144075))))))))))))
               (f :?144075->?144071)))))))))
       ((CARD :((?144075->?144071)->bool)->num)
        ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
          (s :?144075->bool)) (t :?144071->bool)))))) [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [HAS_SIZE]),3,10;
    ((((==>) :bool->bool->bool)
      ((((HAS_SIZE) :((?144075->?144071)->bool)->num->bool)
        ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
          (s :?144075->bool)) (t :?144071->bool)))
       ((((EXP) :num->num->num)
         ((NUMERAL :num->num)
          ((BIT1 :num->num)
           ((BIT0 :num->num)
            ((BIT1 :num->num)
             ((BIT1 :num->num)
              ((BIT0 :num->num)
               ((BIT1 :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
        ((NUMERAL :num->num)
         ((BIT1 :num->num)
          ((BIT1 :num->num)
           ((BIT1 :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))
     ((((==>) :bool->bool->bool)
       ((((HAS_SIZE) :((?144075->?144071)->bool)->num->bool)
         ((GSPEC :((?144075->?144071)->bool)->(?144075->?144071)->bool)
          (\(v :?144075->?144071).
           (((?) :((?144075->?144071)->bool)->bool)
            (\(f :?144075->?144071).
             ((((SETSPEC :(?144075->?144071)->bool->(?144075->?144071)->bool)
                (v :?144075->?144071))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(?144075->?144071)->((?144075->?144071)->bool)->bool)
                   (f :?144075->?144071))
                  ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
                    (s :?144075->bool)) (t :?144071->bool))))
                (((?) :(?144075->bool)->bool)
                 (\(x :?144075).
                  (((?) :(?144075->bool)->bool)
                   (\(y :?144075).
                    ((((/\) :bool->bool->bool)
                      ((((IN) :?144075->(?144075->bool)->bool)
                        (x :?144075)) (s :?144075->bool)))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :?144075->(?144075->bool)->bool)
                         (y :?144075)) (s :?144075->bool)))
                      ((((/\) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((=) :?144075->?144075->bool) (x :?144075))
                          (y :?144075))))
                       ((((=) :?144071->?144071->bool)
                         ((f :?144075->?144071) (x :?144075)))
                        ((f :?144075->?144071) (y :?144075))))))))))))
              (f :?144075->?144071)))))))
        ((((-) :num->num->num)
          ((((EXP) :num->num->num)
            ((NUMERAL :num->num)
             ((BIT1 :num->num)
              ((BIT0 :num->num)
               ((BIT1 :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num)
                  ((BIT1 :num->num)
                   ((BIT1 :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
           ((NUMERAL :num->num)
            ((BIT1 :num->num)
             ((BIT1 :num->num)
              ((BIT1 :num->num)
               ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
         ((((*) :num->num->num)
           ((NUMERAL :num->num)
            ((BIT1 :num->num)
             ((BIT0 :num->num)
              ((BIT1 :num->num)
               ((BIT1 :num->num)
                ((BIT0 :num->num)
                 ((BIT1 :num->num)
                  ((BIT1 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
          ((((*) :num->num->num)
            ((NUMERAL :num->num)
             ((BIT0 :num->num)
              ((BIT0 :num->num)
               ((BIT1 :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num)
                  ((BIT1 :num->num)
                   ((BIT1 :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
           ((((*) :num->num->num)
             ((NUMERAL :num->num)
              ((BIT1 :num->num)
               ((BIT1 :num->num)
                ((BIT0 :num->num)
                 ((BIT1 :num->num)
                  ((BIT0 :num->num)
                   ((BIT1 :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
            ((((*) :num->num->num)
              ((NUMERAL :num->num)
               ((BIT0 :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num)
                  ((BIT1 :num->num)
                   ((BIT0 :num->num)
                    ((BIT1 :num->num)
                     ((BIT1 :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
             ((((*) :num->num->num)
               ((NUMERAL :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num)
                  ((BIT0 :num->num)
                   ((BIT1 :num->num)
                    ((BIT0 :num->num)
                     ((BIT1 :num->num)
                      ((BIT1 :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
              ((((*) :num->num->num)
                ((NUMERAL :num->num)
                 ((BIT0 :num->num)
                  ((BIT0 :num->num)
                   ((BIT0 :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num)
                      ((BIT1 :num->num)
                       ((BIT1 :num->num)
                        ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
               ((((*) :num->num->num)
                 ((NUMERAL :num->num)
                  ((BIT1 :num->num)
                   ((BIT1 :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num)
                      ((BIT0 :num->num)
                       ((BIT1 :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num) (_0 :num))))))))))))
                ((((*) :num->num->num)
                  ((NUMERAL :num->num)
                   ((BIT0 :num->num)
                    ((BIT1 :num->num)
                     ((BIT1 :num->num)
                      ((BIT0 :num->num)
                       ((BIT0 :num->num)
                        ((BIT1 :num->num)
                         ((BIT1 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num) (_0 :num))))))))))))
                 ((((*) :num->num->num)
                   ((NUMERAL :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num)
                      ((BIT1 :num->num)
                       ((BIT0 :num->num)
                        ((BIT0 :num->num)
                         ((BIT1 :num->num)
                          ((BIT1 :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num) (_0 :num))))))))))))
                  ((((*) :num->num->num)
                    ((NUMERAL :num->num)
                     ((BIT0 :num->num)
                      ((BIT0 :num->num)
                       ((BIT1 :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT1 :num->num)
                           ((BIT1 :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num) (_0 :num))))))))))))
                   ((((*) :num->num->num)
                     ((NUMERAL :num->num)
                      ((BIT1 :num->num)
                       ((BIT1 :num->num)
                        ((BIT0 :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num) (_0 :num))))))))))))
                    ((((*) :num->num->num)
                      ((NUMERAL :num->num)
                       ((BIT0 :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num) (_0 :num))))))))))))
                     ((((*) :num->num->num)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT0 :num->num)
                            ((BIT0 :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num) (_0 :num))))))))))))
                      ((((*) :num->num->num)
                        ((NUMERAL :num->num)
                         ((BIT0 :num->num)
                          ((BIT0 :num->num)
                           ((BIT0 :num->num)
                            ((BIT0 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num) (_0 :num))))))))))))
                       ((((*) :num->num->num)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num)
                           ((BIT1 :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num) (_0 :num))))))))))))
                        ((((*) :num->num->num)
                          ((NUMERAL :num->num)
                           ((BIT0 :num->num)
                            ((BIT1 :num->num)
                             ((BIT1 :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))))))))
                         ((((*) :num->num->num)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num)
                             ((BIT0 :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))))))))
                          ((((*) :num->num->num)
                            ((NUMERAL :num->num)
                             ((BIT0 :num->num)
                              ((BIT0 :num->num)
                               ((BIT1 :num->num)
                                ((BIT1 :num->num)
                                 ((BIT1 :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))))))))
                           ((((*) :num->num->num)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num)
                               ((BIT1 :num->num)
                                ((BIT0 :num->num)
                                 ((BIT1 :num->num)
                                  ((BIT1 :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num)
                                     ((BIT0 :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))))))))
                            ((((*) :num->num->num)
                              ((NUMERAL :num->num)
                               ((BIT0 :num->num)
                                ((BIT1 :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT1 :num->num)
                                   ((BIT1 :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num)
                                      ((BIT0 :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))))))))
                             ((((*) :num->num->num)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT1 :num->num)
                                    ((BIT1 :num->num)
                                     ((BIT0 :num->num)
                                      ((BIT1 :num->num)
                                       ((BIT0 :num->num)
                                        ((BIT1 :num->num) (_0 :num))))))))))))
                              ((((*) :num->num->num)
                                ((NUMERAL :num->num)
                                 ((BIT0 :num->num)
                                  ((BIT0 :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num)
                                     ((BIT1 :num->num)
                                      ((BIT0 :num->num)
                                       ((BIT1 :num->num)
                                        ((BIT0 :num->num)
                                         ((BIT1 :num->num) (_0 :num))))))))))))
                               ((((*) :num->num->num)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num)
                                   ((BIT1 :num->num)
                                    ((BIT1 :num->num)
                                     ((BIT0 :num->num)
                                      ((BIT1 :num->num)
                                       ((BIT0 :num->num)
                                        ((BIT1 :num->num)
                                         ((BIT0 :num->num)
                                          ((BIT1 :num->num) (_0 :num))))))))))))
                                ((((DIV) :num->num->num)
                                  ((FACT :num->num)
                                   ((NUMERAL :num->num)
                                    ((BIT0 :num->num)
                                     ((BIT1 :num->num)
                                      ((BIT1 :num->num)
                                       ((BIT0 :num->num)
                                        ((BIT1 :num->num)
                                         ((BIT0 :num->num)
                                          ((BIT1 :num->num)
                                           ((BIT0 :num->num)
                                            ((BIT1 :num->num)
                                             (_0 :num)))))))))))))
                                 ((FACT :num->num)
                                  ((NUMERAL :num->num)
                                   ((BIT0 :num->num)
                                    ((BIT1 :num->num)
                                     ((BIT1 :num->num)
                                      ((BIT0 :num->num)
                                       ((BIT1 :num->num)
                                        ((BIT0 :num->num)
                                         ((BIT1 :num->num)
                                          ((BIT0 :num->num)
                                           ((BIT1 :num->num) (_0 :num)))))))))))))))))))))))))))))))))))))))
      ((((>=) :num->num->bool)
        ((((*) :num->num->num)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
         ((CARD :((?144075->?144071)->bool)->num)
          ((GSPEC :((?144075->?144071)->bool)->(?144075->?144071)->bool)
           (\(v :?144075->?144071).
            (((?) :((?144075->?144071)->bool)->bool)
             (\(f :?144075->?144071).
              ((((SETSPEC :(?144075->?144071)->bool->(?144075->?144071)->bool)
                 (v :?144075->?144071))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(?144075->?144071)->((?144075->?144071)->bool)->bool)
                    (f :?144075->?144071))
                   ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
                     (s :?144075->bool)) (t :?144071->bool))))
                 (((?) :(?144075->bool)->bool)
                  (\(x :?144075).
                   (((?) :(?144075->bool)->bool)
                    (\(y :?144075).
                     ((((/\) :bool->bool->bool)
                       ((((IN) :?144075->(?144075->bool)->bool)
                         (x :?144075)) (s :?144075->bool)))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :?144075->(?144075->bool)->bool)
                          (y :?144075)) (s :?144075->bool)))
                       ((((/\) :bool->bool->bool)
                         (((~) :bool->bool)
                          ((((=) :?144075->?144075->bool) (x :?144075))
                           (y :?144075))))
                        ((((=) :?144071->?144071->bool)
                          ((f :?144075->?144071) (x :?144075)))
                         ((f :?144075->?144071) (y :?144075))))))))))))
               (f :?144075->?144071)))))))))
       ((CARD :((?144075->?144071)->bool)->num)
        ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
          (s :?144075->bool)) (t :?144071->bool)))))) [12]
      by MIZ3_HOL_BRANCHES [""] 1 (SIMP_TAC [DIV_REFL; GSYM LT_NZ; FACT_LT]),3,11;
    ((((==>) :bool->bool->bool)
      ((((HAS_SIZE) :((?144075->?144071)->bool)->num->bool)
        ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
          (s :?144075->bool)) (t :?144071->bool)))
       ((((EXP) :num->num->num)
         ((NUMERAL :num->num)
          ((BIT1 :num->num)
           ((BIT0 :num->num)
            ((BIT1 :num->num)
             ((BIT1 :num->num)
              ((BIT0 :num->num)
               ((BIT1 :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
        ((NUMERAL :num->num)
         ((BIT1 :num->num)
          ((BIT1 :num->num)
           ((BIT1 :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))
     ((((==>) :bool->bool->bool)
       ((((HAS_SIZE) :((?144075->?144071)->bool)->num->bool)
         ((GSPEC :((?144075->?144071)->bool)->(?144075->?144071)->bool)
          (\(v :?144075->?144071).
           (((?) :((?144075->?144071)->bool)->bool)
            (\(f :?144075->?144071).
             ((((SETSPEC :(?144075->?144071)->bool->(?144075->?144071)->bool)
                (v :?144075->?144071))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(?144075->?144071)->((?144075->?144071)->bool)->bool)
                   (f :?144075->?144071))
                  ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
                    (s :?144075->bool)) (t :?144071->bool))))
                (((?) :(?144075->bool)->bool)
                 (\(x :?144075).
                  (((?) :(?144075->bool)->bool)
                   (\(y :?144075).
                    ((((/\) :bool->bool->bool)
                      ((((IN) :?144075->(?144075->bool)->bool)
                        (x :?144075)) (s :?144075->bool)))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :?144075->(?144075->bool)->bool)
                         (y :?144075)) (s :?144075->bool)))
                      ((((/\) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((=) :?144075->?144075->bool) (x :?144075))
                          (y :?144075))))
                       ((((=) :?144071->?144071->bool)
                         ((f :?144075->?144071) (x :?144075)))
                        ((f :?144075->?144071) (y :?144075))))))))))))
              (f :?144075->?144071)))))))
        ((((COND :bool->num->num->num)
           ((((<=) :num->num->bool)
             ((NUMERAL :num->num)
              ((BIT1 :num->num)
               ((BIT1 :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
            ((NUMERAL :num->num)
             ((BIT1 :num->num)
              ((BIT0 :num->num)
               ((BIT1 :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num)
                  ((BIT1 :num->num)
                   ((BIT1 :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))))
          ((((-) :num->num->num)
            ((((EXP) :num->num->num)
              ((NUMERAL :num->num)
               ((BIT1 :num->num)
                ((BIT0 :num->num)
                 ((BIT1 :num->num)
                  ((BIT1 :num->num)
                   ((BIT0 :num->num)
                    ((BIT1 :num->num)
                     ((BIT1 :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
             ((NUMERAL :num->num)
              ((BIT1 :num->num)
               ((BIT1 :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
           ((((DIV) :num->num->num)
             ((FACT :num->num)
              ((NUMERAL :num->num)
               ((BIT1 :num->num)
                ((BIT0 :num->num)
                 ((BIT1 :num->num)
                  ((BIT1 :num->num)
                   ((BIT0 :num->num)
                    ((BIT1 :num->num)
                     ((BIT1 :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))))
            ((FACT :num->num)
             ((NUMERAL :num->num)
              ((BIT0 :num->num)
               ((BIT1 :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num)
                  ((BIT1 :num->num)
                   ((BIT0 :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))))))
         ((((EXP) :num->num->num)
           ((NUMERAL :num->num)
            ((BIT1 :num->num)
             ((BIT0 :num->num)
              ((BIT1 :num->num)
               ((BIT1 :num->num)
                ((BIT0 :num->num)
                 ((BIT1 :num->num)
                  ((BIT1 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
          ((NUMERAL :num->num)
           ((BIT1 :num->num)
            ((BIT1 :num->num)
             ((BIT1 :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
      ((((>=) :num->num->bool)
        ((((*) :num->num->num)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
         ((CARD :((?144075->?144071)->bool)->num)
          ((GSPEC :((?144075->?144071)->bool)->(?144075->?144071)->bool)
           (\(v :?144075->?144071).
            (((?) :((?144075->?144071)->bool)->bool)
             (\(f :?144075->?144071).
              ((((SETSPEC :(?144075->?144071)->bool->(?144075->?144071)->bool)
                 (v :?144075->?144071))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(?144075->?144071)->((?144075->?144071)->bool)->bool)
                    (f :?144075->?144071))
                   ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
                     (s :?144075->bool)) (t :?144071->bool))))
                 (((?) :(?144075->bool)->bool)
                  (\(x :?144075).
                   (((?) :(?144075->bool)->bool)
                    (\(y :?144075).
                     ((((/\) :bool->bool->bool)
                       ((((IN) :?144075->(?144075->bool)->bool)
                         (x :?144075)) (s :?144075->bool)))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :?144075->(?144075->bool)->bool)
                          (y :?144075)) (s :?144075->bool)))
                       ((((/\) :bool->bool->bool)
                         (((~) :bool->bool)
                          ((((=) :?144075->?144075->bool) (x :?144075))
                           (y :?144075))))
                        ((((=) :?144071->?144071->bool)
                          ((f :?144075->?144071) (x :?144075)))
                         ((f :?144075->?144071) (y :?144075))))))))))))
               (f :?144075->?144071)))))))))
       ((CARD :((?144075->?144071)->bool)->num)
        ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
          (s :?144075->bool)) (t :?144071->bool)))))) [13] by MIZ3_HOL_BRANCHES [""] 1 (REPEAT
  (CHANGED_TAC
     (then_ (SIMP_TAC [FACT_DIV_SIMP; ARITH_LE; ARITH_LT])
        (CONV_TAC (ONCE_DEPTH_CONV NUM_SUB_CONV))))),3,12;
    ((((==>) :bool->bool->bool)
      ((((HAS_SIZE) :((?144075->?144071)->bool)->num->bool)
        ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
          (s :?144075->bool)) (t :?144071->bool)))
       ((((EXP) :num->num->num)
         ((NUMERAL :num->num)
          ((BIT1 :num->num)
           ((BIT0 :num->num)
            ((BIT1 :num->num)
             ((BIT1 :num->num)
              ((BIT0 :num->num)
               ((BIT1 :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
        ((NUMERAL :num->num)
         ((BIT1 :num->num)
          ((BIT1 :num->num)
           ((BIT1 :num->num)
            ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))
     ((((==>) :bool->bool->bool)
       ((((HAS_SIZE) :((?144075->?144071)->bool)->num->bool)
         ((GSPEC :((?144075->?144071)->bool)->(?144075->?144071)->bool)
          (\(v :?144075->?144071).
           (((?) :((?144075->?144071)->bool)->bool)
            (\(f :?144075->?144071).
             ((((SETSPEC :(?144075->?144071)->bool->(?144075->?144071)->bool)
                (v :?144075->?144071))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(?144075->?144071)->((?144075->?144071)->bool)->bool)
                   (f :?144075->?144071))
                  ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
                    (s :?144075->bool)) (t :?144071->bool))))
                (((?) :(?144075->bool)->bool)
                 (\(x :?144075).
                  (((?) :(?144075->bool)->bool)
                   (\(y :?144075).
                    ((((/\) :bool->bool->bool)
                      ((((IN) :?144075->(?144075->bool)->bool)
                        (x :?144075)) (s :?144075->bool)))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :?144075->(?144075->bool)->bool)
                         (y :?144075)) (s :?144075->bool)))
                      ((((/\) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((=) :?144075->?144075->bool) (x :?144075))
                          (y :?144075))))
                       ((((=) :?144071->?144071->bool)
                         ((f :?144075->?144071) (x :?144075)))
                        ((f :?144075->?144071) (y :?144075))))))))))))
              (f :?144075->?144071)))))))
        ((((COND :bool->num->num->num)
           ((((<=) :num->num->bool)
             ((NUMERAL :num->num)
              ((BIT1 :num->num)
               ((BIT1 :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
            ((NUMERAL :num->num)
             ((BIT1 :num->num)
              ((BIT0 :num->num)
               ((BIT1 :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num)
                  ((BIT1 :num->num)
                   ((BIT1 :num->num)
                    ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))))
          ((((-) :num->num->num)
            ((((EXP) :num->num->num)
              ((NUMERAL :num->num)
               ((BIT1 :num->num)
                ((BIT0 :num->num)
                 ((BIT1 :num->num)
                  ((BIT1 :num->num)
                   ((BIT0 :num->num)
                    ((BIT1 :num->num)
                     ((BIT1 :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
             ((NUMERAL :num->num)
              ((BIT1 :num->num)
               ((BIT1 :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
           ((((DIV) :num->num->num)
             ((FACT :num->num)
              ((NUMERAL :num->num)
               ((BIT1 :num->num)
                ((BIT0 :num->num)
                 ((BIT1 :num->num)
                  ((BIT1 :num->num)
                   ((BIT0 :num->num)
                    ((BIT1 :num->num)
                     ((BIT1 :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))))
            ((FACT :num->num)
             ((((-) :num->num->num)
               ((NUMERAL :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num)
                  ((BIT1 :num->num)
                   ((BIT1 :num->num)
                    ((BIT0 :num->num)
                     ((BIT1 :num->num)
                      ((BIT1 :num->num)
                       ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
              ((NUMERAL :num->num)
               ((BIT1 :num->num)
                ((BIT1 :num->num)
                 ((BIT1 :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
         ((((EXP) :num->num->num)
           ((NUMERAL :num->num)
            ((BIT1 :num->num)
             ((BIT0 :num->num)
              ((BIT1 :num->num)
               ((BIT1 :num->num)
                ((BIT0 :num->num)
                 ((BIT1 :num->num)
                  ((BIT1 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
          ((NUMERAL :num->num)
           ((BIT1 :num->num)
            ((BIT1 :num->num)
             ((BIT1 :num->num)
              ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
      ((((>=) :num->num->bool)
        ((((*) :num->num->num)
          ((NUMERAL :num->num)
           ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
         ((CARD :((?144075->?144071)->bool)->num)
          ((GSPEC :((?144075->?144071)->bool)->(?144075->?144071)->bool)
           (\(v :?144075->?144071).
            (((?) :((?144075->?144071)->bool)->bool)
             (\(f :?144075->?144071).
              ((((SETSPEC :(?144075->?144071)->bool->(?144075->?144071)->bool)
                 (v :?144075->?144071))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(?144075->?144071)->((?144075->?144071)->bool)->bool)
                    (f :?144075->?144071))
                   ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
                     (s :?144075->bool)) (t :?144071->bool))))
                 (((?) :(?144075->bool)->bool)
                  (\(x :?144075).
                   (((?) :(?144075->bool)->bool)
                    (\(y :?144075).
                     ((((/\) :bool->bool->bool)
                       ((((IN) :?144075->(?144075->bool)->bool)
                         (x :?144075)) (s :?144075->bool)))
                      ((((/\) :bool->bool->bool)
                        ((((IN) :?144075->(?144075->bool)->bool)
                          (y :?144075)) (s :?144075->bool)))
                       ((((/\) :bool->bool->bool)
                         (((~) :bool->bool)
                          ((((=) :?144075->?144075->bool) (x :?144075))
                           (y :?144075))))
                        ((((=) :?144071->?144071->bool)
                          ((f :?144075->?144071) (x :?144075)))
                         ((f :?144075->?144071) (y :?144075))))))))))))
               (f :?144075->?144071)))))))))
       ((CARD :((?144075->?144071)->bool)->num)
        ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
          (s :?144075->bool)) (t :?144071->bool)))))) [14]
      by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC (ONCE_DEPTH_CONV NUM_SUB_CONV)),3,13;
    ((((==>) :bool->bool->bool)
      ((((HAS_SIZE) :((?144075->?144071)->bool)->num->bool)
        ((GSPEC :((?144075->?144071)->bool)->(?144075->?144071)->bool)
         (\(v :?144075->?144071).
          (((?) :((?144075->?144071)->bool)->bool)
           (\(f :?144075->?144071).
            ((((SETSPEC :(?144075->?144071)->bool->(?144075->?144071)->bool)
               (v :?144075->?144071))
              ((((/\) :bool->bool->bool)
                ((((IN) :(?144075->?144071)->((?144075->?144071)->bool)->bool)
                  (f :?144075->?144071))
                 ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
                   (s :?144075->bool)) (t :?144071->bool))))
               (((?) :(?144075->bool)->bool)
                (\(x :?144075).
                 (((?) :(?144075->bool)->bool)
                  (\(y :?144075).
                   ((((/\) :bool->bool->bool)
                     ((((IN) :?144075->(?144075->bool)->bool)
                       (x :?144075)) (s :?144075->bool)))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :?144075->(?144075->bool)->bool)
                        (y :?144075)) (s :?144075->bool)))
                     ((((/\) :bool->bool->bool)
                       (((~) :bool->bool)
                        ((((=) :?144075->?144075->bool) (x :?144075))
                         (y :?144075))))
                      ((((=) :?144071->?144071->bool)
                        ((f :?144075->?144071) (x :?144075)))
                       ((f :?144075->?144071) (y :?144075))))))))))))
             (f :?144075->?144071)))))))
       ((((COND :bool->num->num->num)
          ((((<=) :num->num->bool)
            ((NUMERAL :num->num)
             ((BIT1 :num->num)
              ((BIT1 :num->num)
               ((BIT1 :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))
           ((NUMERAL :num->num)
            ((BIT1 :num->num)
             ((BIT0 :num->num)
              ((BIT1 :num->num)
               ((BIT1 :num->num)
                ((BIT0 :num->num)
                 ((BIT1 :num->num)
                  ((BIT1 :num->num)
                   ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))))
         ((((-) :num->num->num)
           ((((EXP) :num->num->num)
             ((NUMERAL :num->num)
              ((BIT1 :num->num)
               ((BIT0 :num->num)
                ((BIT1 :num->num)
                 ((BIT1 :num->num)
                  ((BIT0 :num->num)
                   ((BIT1 :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
            ((NUMERAL :num->num)
             ((BIT1 :num->num)
              ((BIT1 :num->num)
               ((BIT1 :num->num)
                ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))
          ((((DIV) :num->num->num)
            ((FACT :num->num)
             ((NUMERAL :num->num)
              ((BIT1 :num->num)
               ((BIT0 :num->num)
                ((BIT1 :num->num)
                 ((BIT1 :num->num)
                  ((BIT0 :num->num)
                   ((BIT1 :num->num)
                    ((BIT1 :num->num)
                     ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))))
           ((FACT :num->num)
            ((((-) :num->num->num)
              ((NUMERAL :num->num)
               ((BIT1 :num->num)
                ((BIT0 :num->num)
                 ((BIT1 :num->num)
                  ((BIT1 :num->num)
                   ((BIT0 :num->num)
                    ((BIT1 :num->num)
                     ((BIT1 :num->num)
                      ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
             ((NUMERAL :num->num)
              ((BIT1 :num->num)
               ((BIT1 :num->num)
                ((BIT1 :num->num)
                 ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
        ((((EXP) :num->num->num)
          ((NUMERAL :num->num)
           ((BIT1 :num->num)
            ((BIT0 :num->num)
             ((BIT1 :num->num)
              ((BIT1 :num->num)
               ((BIT0 :num->num)
                ((BIT1 :num->num)
                 ((BIT1 :num->num)
                  ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num))))))))))))
         ((NUMERAL :num->num)
          ((BIT1 :num->num)
           ((BIT1 :num->num)
            ((BIT1 :num->num)
             ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))))))))
     ((((>=) :num->num->bool)
       ((((*) :num->num->num)
         ((NUMERAL :num->num)
          ((BIT0 :num->num) ((BIT1 :num->num) (_0 :num)))))
        ((CARD :((?144075->?144071)->bool)->num)
         ((GSPEC :((?144075->?144071)->bool)->(?144075->?144071)->bool)
          (\(v :?144075->?144071).
           (((?) :((?144075->?144071)->bool)->bool)
            (\(f :?144075->?144071).
             ((((SETSPEC :(?144075->?144071)->bool->(?144075->?144071)->bool)
                (v :?144075->?144071))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(?144075->?144071)->((?144075->?144071)->bool)->bool)
                   (f :?144075->?144071))
                  ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
                    (s :?144075->bool)) (t :?144071->bool))))
                (((?) :(?144075->bool)->bool)
                 (\(x :?144075).
                  (((?) :(?144075->bool)->bool)
                   (\(y :?144075).
                    ((((/\) :bool->bool->bool)
                      ((((IN) :?144075->(?144075->bool)->bool)
                        (x :?144075)) (s :?144075->bool)))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :?144075->(?144075->bool)->bool)
                         (y :?144075)) (s :?144075->bool)))
                      ((((/\) :bool->bool->bool)
                        (((~) :bool->bool)
                         ((((=) :?144075->?144075->bool) (x :?144075))
                          (y :?144075))))
                       ((((=) :?144071->?144071->bool)
                         ((f :?144075->?144071) (x :?144075)))
                        ((f :?144075->?144071) (y :?144075))))))))))))
              (f :?144075->?144071)))))))))
      ((CARD :((?144075->?144071)->bool)->num)
       ((((-->) :(?144075->bool)->(?144071->bool)->(?144075->?144071)->bool)
         (s :?144075->bool)) (t :?144071->bool))))) [15]
      by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP HAS_SIZE_FUNSPACE))),3,14;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (FIRST_ASSUM ((o) MP_TAC (MATCH_MP BIRTHDAY_THM))),3,15;
qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),2;
|miz}));;

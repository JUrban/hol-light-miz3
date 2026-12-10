(* ========================================================================= *)
(* Ballot problem.                                                           *)
(* ========================================================================= *)

needs "Library/binomial.ml";;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Restricted function space.                                                *)
(* ------------------------------------------------------------------------- *)

parse_as_infix("-->",(13,"right"));;

let funspace = new_definition
 `(s --> t) = {f:A->B | (!x. x IN s ==> f(x) IN t) /\
                        (!x. ~(x IN s) ==> f(x) = @y. T)}`;;

let FUNSPACE_EMPTY = Miz3_inline.prove
 (`({} --> t) = {(\x. @y. T)}`,
  ("@binding:100/ballot.ml:19:4:FUNSPACE_EMPTY:0", {miz|parameter t be ?144965->bool;
{} --> (t:?144965->bool) = {(\(x:?144961). @(y:?144965). (T:bool))} [1]
proof
  !(x:?144961->?144965).
      (!(x':?144961).
           (x:?144961->?144965) (x':?144961) = (@(y:?144965). (T:bool))) =
      (x:?144961->?144965) =
      (\(x:?144961). @(y:?144965). (T:bool)) [2]
    by REWRITE_TAC [FUN_EQ_THM];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; IN_SING; funspace; IN_ELIM_THM; NOT_IN_EMPTY]),2;
|miz}));;

let HAS_SIZE_FUNSPACE = Miz3_inline.prove
 (`!s:A->bool t:B->bool m n.
        s HAS_SIZE m /\ t HAS_SIZE n ==> (s --> t) HAS_SIZE (n EXP m)`,
  ("@binding:100/ballot.ml:24:4:HAS_SIZE_FUNSPACE:0", {miz|!(s:A->bool) (t:B->bool) (m:num) (n:num).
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
          by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""; ""] 1 (REWRITE_TAC [FUN_EQ_THM])),14,13,12,11,10,18,17,19;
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
            by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""; ""; ""] (ASM_MESON_TAC [IN_INSERT])),14,13,12,11,10,26,25,24;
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

let FINITE_FUNSPACE = Miz3_inline.prove
 (`!s t. FINITE s /\ FINITE t ==> FINITE(s --> t)`,
  ("@binding:100/ballot.ml:69:4:FINITE_FUNSPACE:0", {miz|!(s:?145131->bool) (t:?145133->bool).
    (FINITE:(?145131->bool)->bool) (s:?145131->bool) /\
    (FINITE:(?145133->bool)->bool) (t:?145133->bool)
    ==> (FINITE:((?145131->?145133)->bool)->bool)
        ((s:?145131->bool) --> (t:?145133->bool)) [1] by MESON_TAC [HAS_SIZE_FUNSPACE; HAS_SIZE];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Definition of the problem.                                                *)
(* ------------------------------------------------------------------------- *)

let vote_INDUCT,vote_RECURSION = define_type
 "vote = A | B";;

let all_countings = new_definition
 `all_countings a b =
        let n = a + b in
        CARD {f | f IN (1..n --> {A,B}) /\
                  CARD { i | i IN 1..n /\ f(i) = A} = a /\
                  CARD { i | i IN 1..n /\ f(i) = B} = b}`;;

let valid_countings = new_definition
 `valid_countings a b =
        let n = a + b in
        CARD {f | f IN (1..n --> {A,B}) /\
                  CARD { i | i IN 1..n /\ f(i) = A} = a /\
                  CARD { i | i IN 1..n /\ f(i) = B} = b /\
                  !m. 1 <= m /\ m <= n
                      ==> CARD { i | i IN 1..m /\ f(i) = A} >
                          CARD { i | i IN 1..m /\ f(i) = B}}`;;

(* ------------------------------------------------------------------------- *)
(* Various lemmas.                                                           *)
(* ------------------------------------------------------------------------- *)

let vote_CASES = (Miz3_inline.theorem "@binding:100/ballot.ml:101:4:vote_CASES:0" {miz|!(x:vote). (x:vote) = (A:vote) \/ (x:vote) = (B:vote) [1] by exec_tactic "ACCEPT_TAC (cases \"vote\")";
|miz})
and vote_DISTINCT = (Miz3_inline.theorem "@binding:100/ballot.ml:102:4:vote_DISTINCT:0" {miz|~((A:vote) = (B:vote)) [1] by ACCEPT_TAC (distinctness "vote");
|miz});;

let FINITE_COUNTINGS = Miz3_inline.prove
 (`FINITE {f | f IN (1..n --> {A,B}) /\ P f}`,
  ("@binding:100/ballot.ml:104:4:FINITE_COUNTINGS:0", {miz|parameter n be num;
parameter P be (num->vote)->bool;
(FINITE:((num->vote)->bool)->bool)
{(f:num->vote) | (f:num->vote) IN 1..(n:num) --> {(A:vote), (B:vote)} /\
                 (P:(num->vote)->bool) (f:num->vote)} [1]
proof
  (FINITE:(num->bool)->bool) (1..(n:num)) /\
  (FINITE:(vote->bool)->bool) {(A:vote), (B:vote)} [2]
    by REWRITE_TAC [FINITE_NUMSEG; FINITE_INSERT; FINITE_RULES];
  (FINITE:((num->vote)->bool)->bool)
  (1..(n:num) --> {(A:vote), (B:vote)}) [3]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_FUNSPACE),2;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC FINITE_RESTRICT),3;
|miz}));;

let UNIV_VOTE = Miz3_inline.prove
 (`(:vote) = {A,B}`,
  ("@binding:100/ballot.ml:110:4:UNIV_VOTE:0", {miz|(:vote) = {(A:vote), (B:vote)} [1] by REWRITE_TAC [EXTENSION; IN_UNIV; IN_INSERT; NOT_IN_EMPTY; vote_CASES];
|miz}));;

let ADD1_NOT_IN_NUMSEG = Miz3_inline.prove
 (`!m n. ~((n + 1) IN m..n)`,
  ("@binding:100/ballot.ml:114:4:ADD1_NOT_IN_NUMSEG:0", {miz|!(m:num) (n:num). ~((n:num) + 1 IN (m:num)..(n:num)) [1]
proof
  !(m:num) (n:num). ~((m:num) <= (n:num) + 1 /\ (n:num) + 1 <= (n:num)) [2]
    by ARITH_TAC;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_NUMSEG]),2;
|miz}));;

let NUMSEG_1_CLAUSES = Miz3_inline.prove
 (`!n. 1..(n+1) = (n + 1) INSERT (1..n)`,
  ("@binding:100/ballot.ml:118:4:NUMSEG_1_CLAUSES:0", {miz|!(n:num). 1..(n:num) + 1 = ((n:num) + 1) INSERT (1..(n:num)) [1] by REWRITE_TAC [GSYM ADD1; NUMSEG_CLAUSES; ARITH_RULE (parse_term "1 <= SUC n")];
|miz}));;

let NUMSEG_RESTRICT_SUC = Miz3_inline.prove
 (`{i | i IN 1..(n+1) /\ P i} =
        if P(n + 1) then (n + 1) INSERT {i | i IN 1..n /\ P i}
        else {i | i IN 1..n /\ P i}`,
  ("@binding:100/ballot.ml:122:4:NUMSEG_RESTRICT_SUC:0", {miz|parameter n be num;
parameter P be num->bool;
((((=) :(num->bool)->(num->bool)->bool)
  ((GSPEC :(num->bool)->num->bool)
   (\(v :num).
    (((?) :(num->bool)->bool)
     (\(i :num).
      ((((SETSPEC :num->bool->num->bool) (v :num))
        ((((/\) :bool->bool->bool)
          ((((IN) :num->(num->bool)->bool) (i :num))
           ((((..) :num->num->num->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            ((((+) :num->num->num) (n :num))
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
         ((P :num->bool) (i :num)))) (i :num)))))))
 ((((COND :bool->(num->bool)->(num->bool)->num->bool)
    ((P :num->bool)
     ((((+) :num->num->num) (n :num))
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
   ((((INSERT) :num->(num->bool)->num->bool)
     ((((+) :num->num->num) (n :num))
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
    ((GSPEC :(num->bool)->num->bool)
     (\(v :num).
      (((?) :(num->bool)->bool)
       (\(i :num).
        ((((SETSPEC :num->bool->num->bool) (v :num))
          ((((/\) :bool->bool->bool)
            ((((IN) :num->(num->bool)->bool) (i :num))
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (n :num)))) ((P :num->bool) (i :num)))) (i :num))))))))
  ((GSPEC :(num->bool)->num->bool)
   (\(v :num).
    (((?) :(num->bool)->bool)
     (\(i :num).
      ((((SETSPEC :num->bool->num->bool) (v :num))
        ((((/\) :bool->bool->bool)
          ((((IN) :num->(num->bool)->bool) (i :num))
           ((((..) :num->num->num->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            (n :num)))) ((P :num->bool) (i :num)))) (i :num)))))))) [1]
proof
  (P:num->bool) ((n:num) + 1)
  ==> {(i:num) | (i:num) IN 1..(n:num) + 1 /\ (P:num->bool) (i:num)} =
      ((n:num) + 1) INSERT
      {(i:num) | (i:num) IN 1..(n:num) /\ (P:num->bool) (i:num)} [2]
  proof
    assume (P:num->bool) ((n:num) + 1) [3];
    !(x:num).
        (((x:num) = (n:num) + 1 \/ (x:num) IN 1..(n:num)) /\
         (P:num->bool) (x:num)) =
        ((x:num) = (n:num) + 1 \/
         (x:num) IN 1..(n:num) /\ (P:num->bool) (x:num)) [4]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [ADD1_NOT_IN_NUMSEG]),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [EXTENSION; IN_ELIM_THM; NUMSEG_1_CLAUSES; IN_INSERT]),3,4;
  ~(P:num->bool) ((n:num) + 1)
  ==> {(i:num) | (i:num) IN 1..(n:num) + 1 /\ (P:num->bool) (i:num)} =
      {(i:num) | (i:num) IN 1..(n:num) /\ (P:num->bool) (i:num)} [5]
  proof
    assume ~(P:num->bool) ((n:num) + 1) [6];
    !(x:num).
        (((x:num) = (n:num) + 1 \/ (x:num) IN 1..(n:num)) /\
         (P:num->bool) (x:num)) =
        ((x:num) IN 1..(n:num) /\ (P:num->bool) (x:num)) [7]
      by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC [ADD1_NOT_IN_NUMSEG]),6;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [EXTENSION; IN_ELIM_THM; NUMSEG_1_CLAUSES; IN_INSERT]),6,7;
qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,5;
|miz}));;

let CARD_NUMSEG_RESTRICT_SUC = Miz3_inline.prove
 (`CARD {i | i IN 1..(n+1) /\ P i} =
        if P(n + 1) then CARD {i | i IN 1..n /\ P i} + 1
        else CARD {i | i IN 1..n /\ P i}`,
  ("@binding:100/ballot.ml:130:4:CARD_NUMSEG_RESTRICT_SUC:0", {miz|parameter n be num;
parameter P be num->bool;
((((=) :num->num->bool)
  ((CARD :(num->bool)->num)
   ((GSPEC :(num->bool)->num->bool)
    (\(v :num).
     (((?) :(num->bool)->bool)
      (\(i :num).
       ((((SETSPEC :num->bool->num->bool) (v :num))
         ((((/\) :bool->bool->bool)
           ((((IN) :num->(num->bool)->bool) (i :num))
            ((((..) :num->num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             ((((+) :num->num->num) (n :num))
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
          ((P :num->bool) (i :num)))) (i :num))))))))
 ((((COND :bool->num->num->num)
    ((P :num->bool)
     ((((+) :num->num->num) (n :num))
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
   ((((+) :num->num->num)
     ((CARD :(num->bool)->num)
      ((GSPEC :(num->bool)->num->bool)
       (\(v :num).
        (((?) :(num->bool)->bool)
         (\(i :num).
          ((((SETSPEC :num->bool->num->bool) (v :num))
            ((((/\) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (i :num))
               ((((..) :num->num->num->bool)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                (n :num)))) ((P :num->bool) (i :num)))) (i :num))))))))
    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
  ((CARD :(num->bool)->num)
   ((GSPEC :(num->bool)->num->bool)
    (\(v :num).
     (((?) :(num->bool)->bool)
      (\(i :num).
       ((((SETSPEC :num->bool->num->bool) (v :num))
         ((((/\) :bool->bool->bool)
           ((((IN) :num->(num->bool)->bool) (i :num))
            ((((..) :num->num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (n :num)))) ((P :num->bool) (i :num)))) (i :num))))))))) [1]
proof
  ((((==>) :bool->bool->bool)
    ((P :num->bool)
     ((((+) :num->num->num) (n :num))
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
   ((((=) :num->num->bool)
     ((CARD :(num->bool)->num)
      ((((INSERT) :num->(num->bool)->num->bool)
        ((((+) :num->num->num) (n :num))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
       ((GSPEC :(num->bool)->num->bool)
        (\(v :num).
         (((?) :(num->bool)->bool)
          (\(i :num).
           ((((SETSPEC :num->bool->num->bool) (v :num))
             ((((/\) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (i :num))
                ((((..) :num->num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 (n :num)))) ((P :num->bool) (i :num)))) (i :num)))))))))
    ((((COND :bool->num->num->num) (T :bool))
      ((((+) :num->num->num)
        ((CARD :(num->bool)->num)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(i :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((/\) :bool->bool->bool)
                 ((((IN) :num->(num->bool)->bool) (i :num))
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (n :num)))) ((P :num->bool) (i :num)))) (i :num))))))))
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
     ((CARD :(num->bool)->num)
      ((GSPEC :(num->bool)->num->bool)
       (\(v :num).
        (((?) :(num->bool)->bool)
         (\(i :num).
          ((((SETSPEC :num->bool->num->bool) (v :num))
            ((((/\) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (i :num))
               ((((..) :num->num->num->bool)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                (n :num)))) ((P :num->bool) (i :num)))) (i :num)))))))))) [2]
  proof
    assume (P:num->bool) ((n:num) + 1) [3];
    ((((=) :num->num->bool)
    ((((COND :bool->num->num->num)
     ((((IN) :num->(num->bool)->bool)
       ((((+) :num->num->num) (n :num))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
      ((GSPEC :(num->bool)->num->bool)
       (\(v :num).
        (((?) :(num->bool)->bool)
         (\(i :num).
          ((((SETSPEC :num->bool->num->bool) (v :num))
            ((((/\) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (i :num))
               ((((..) :num->num->num->bool)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                (n :num)))) ((P :num->bool) (i :num)))) (i :num))))))))
    ((CARD :(num->bool)->num)
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(num->bool)->bool)
        (\(i :num).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           ((((/\) :bool->bool->bool)
             ((((IN) :num->(num->bool)->bool) (i :num))
              ((((..) :num->num->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               (n :num)))) ((P :num->bool) (i :num)))) (i :num))))))))
    ((SUC :num->num)
    ((CARD :(num->bool)->num)
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(num->bool)->bool)
        (\(i :num).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           ((((/\) :bool->bool->bool)
             ((((IN) :num->(num->bool)->bool) (i :num))
              ((((..) :num->num->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               (n :num)))) ((P :num->bool) (i :num)))) (i :num))))))))))
    ((((+) :num->num->num)
    ((CARD :(num->bool)->num)
    ((GSPEC :(num->bool)->num->bool)
     (\(v :num).
      (((?) :(num->bool)->bool)
       (\(i :num).
        ((((SETSPEC :num->bool->num->bool) (v :num))
          ((((/\) :bool->bool->bool)
            ((((IN) :num->(num->bool)->bool) (i :num))
             ((((..) :num->num->num->bool)
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
              (n :num)))) ((P :num->bool) (i :num)))) (i :num))))))))
    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))) [4]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [IN_ELIM_THM; ADD1_NOT_IN_NUMSEG; ADD1]),3;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [CARD_CLAUSES; FINITE_RESTRICT; FINITE_NUMSEG]),3,4;
  ((((==>) :bool->bool->bool)
    (((~) :bool->bool)
     ((P :num->bool)
      ((((+) :num->num->num) (n :num))
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
   ((((=) :num->num->bool)
     ((CARD :(num->bool)->num)
      ((GSPEC :(num->bool)->num->bool)
       (\(v :num).
        (((?) :(num->bool)->bool)
         (\(i :num).
          ((((SETSPEC :num->bool->num->bool) (v :num))
            ((((/\) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (i :num))
               ((((..) :num->num->num->bool)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                (n :num)))) ((P :num->bool) (i :num)))) (i :num))))))))
    ((((COND :bool->num->num->num) (F :bool))
      ((((+) :num->num->num)
        ((CARD :(num->bool)->num)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(i :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((/\) :bool->bool->bool)
                 ((((IN) :num->(num->bool)->bool) (i :num))
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (n :num)))) ((P :num->bool) (i :num)))) (i :num))))))))
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
     ((CARD :(num->bool)->num)
      ((GSPEC :(num->bool)->num->bool)
       (\(v :num).
        (((?) :(num->bool)->bool)
         (\(i :num).
          ((((SETSPEC :num->bool->num->bool) (v :num))
            ((((/\) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (i :num))
               ((((..) :num->num->num->bool)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                (n :num)))) ((P :num->bool) (i :num)))) (i :num)))))))))) [5]
  proof
    assume ~(P:num->bool) ((n:num) + 1) [6];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [CARD_CLAUSES; FINITE_RESTRICT; FINITE_NUMSEG]),6;
  ((((=) :num->num->bool)
    ((CARD :(num->bool)->num)
     ((((COND :bool->(num->bool)->(num->bool)->num->bool)
        ((P :num->bool)
         ((((+) :num->num->num) (n :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((((INSERT) :num->(num->bool)->num->bool)
         ((((+) :num->num->num) (n :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(i :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              ((((/\) :bool->bool->bool)
                ((((IN) :num->(num->bool)->bool) (i :num))
                 ((((..) :num->num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (n :num)))) ((P :num->bool) (i :num)))) (i :num))))))))
      ((GSPEC :(num->bool)->num->bool)
       (\(v :num).
        (((?) :(num->bool)->bool)
         (\(i :num).
          ((((SETSPEC :num->bool->num->bool) (v :num))
            ((((/\) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (i :num))
               ((((..) :num->num->num->bool)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                (n :num)))) ((P :num->bool) (i :num)))) (i :num)))))))))
   ((((COND :bool->num->num->num)
      ((P :num->bool)
       ((((+) :num->num->num) (n :num))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
     ((((+) :num->num->num)
       ((CARD :(num->bool)->num)
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(i :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              ((((/\) :bool->bool->bool)
                ((((IN) :num->(num->bool)->bool) (i :num))
                 ((((..) :num->num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (n :num)))) ((P :num->bool) (i :num)))) (i :num))))))))
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
    ((CARD :(num->bool)->num)
     ((GSPEC :(num->bool)->num->bool)
      (\(v :num).
       (((?) :(num->bool)->bool)
        (\(i :num).
         ((((SETSPEC :num->bool->num->bool) (v :num))
           ((((/\) :bool->bool->bool)
             ((((IN) :num->(num->bool)->bool) (i :num))
              ((((..) :num->num->num->bool)
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
               (n :num)))) ((P :num->bool) (i :num)))) (i :num))))))))) [7]
    by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),2,5;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NUMSEG_RESTRICT_SUC]),7;
|miz}));;

let FORALL_RANGE_SUC = Miz3_inline.prove
 (`(!i. 1 <= i /\ i <= n + 1 ==> P i) <=>
      P(n + 1) /\ (!i. 1 <= i /\ i <= n ==> P i)`,
  ("@binding:100/ballot.ml:139:4:FORALL_RANGE_SUC:0", {miz|parameter n be num;
parameter P be num->bool;
(!(i:num).
     1 <= (i:num) /\ (i:num) <= (n:num) + 1 ==> (P:num->bool) (i:num)) =
((P:num->bool) ((n:num) + 1) /\
 (!(i:num).
      1 <= (i:num) /\ (i:num) <= (n:num) ==> (P:num->bool) (i:num))) [1]
proof
  (!(i:num).
       1 <= (i:num) /\ ((i:num) <= (n:num) \/ (i:num) = (n:num) + 1)
       ==> (P:num->bool) (i:num)) =
  ((P:num->bool) ((n:num) + 1) /\
   (!(i:num).
        1 <= (i:num) /\ (i:num) <= (n:num) ==> (P:num->bool) (i:num))) [2]
    by MESON_TAC [ARITH_RULE (parse_term "1 <= n + 1")];
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ARITH_RULE (parse_term "i <= n + 1 <=> i <= n \\/ i = n + 1")]),2;
|miz}));;

let IN_NUMSEG_RESTRICT_FALSE = Miz3_inline.prove
 (`m <= n
   ==> (i IN 1..m /\ (if i = n + 1 then p i else q i) <=> i IN 1..m /\ q i)`,
  ("@binding:100/ballot.ml:145:4:IN_NUMSEG_RESTRICT_FALSE:0", {miz|parameter n m i be num;
parameter p q be num->bool;
(m:num) <= (n:num)
==> ((i:num) IN 1..(m:num) /\
     (if (i:num) = (n:num) + 1
      then (p:num->bool) (i:num)
      else (q:num->bool) (i:num))) =
    ((i:num) IN 1..(m:num) /\ (q:num->bool) (i:num)) [1]
proof
  (m:num) <= (n:num)
  ==> ((1 <= (i:num) /\ (i:num) <= (m:num)) /\
       (if (i:num) = (n:num) + 1
        then (p:num->bool) (i:num)
        else (q:num->bool) (i:num))) =
      ((1 <= (i:num) /\ (i:num) <= (m:num)) /\ (q:num->bool) (i:num)) [2]
    by MESON_TAC [ARITH_RULE (parse_term "i <= m /\\ m <= n ==> ~(i = n + 1)")];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_NUMSEG]),2;
|miz}));;

let CARD_NUMSEG_RESTRICT_EXTREMA = Miz3_inline.prove
 (`(CARD {i | i IN 1..n /\ P i} = n <=> !i. 1 <= i /\ i <= n ==> P i) /\
   (CARD {i | i IN 1..n /\ P i} = 0 <=> !i. 1 <= i /\ i <= n ==> ~(P i))`,
  ("@binding:100/ballot.ml:151:4:CARD_NUMSEG_RESTRICT_EXTREMA:0", {miz|parameter n be num;
parameter P be num->bool;
((((/\) :bool->bool->bool)
  ((((=) :bool->bool->bool)
    ((((=) :num->num->bool)
      ((CARD :(num->bool)->num)
       ((GSPEC :(num->bool)->num->bool)
        (\(v :num).
         (((?) :(num->bool)->bool)
          (\(i :num).
           ((((SETSPEC :num->bool->num->bool) (v :num))
             ((((/\) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (i :num))
                ((((..) :num->num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 (n :num)))) ((P :num->bool) (i :num)))) (i :num))))))))
     (n :num)))
   (((!) :(num->bool)->bool)
    (\(i :num).
     ((((==>) :bool->bool->bool)
       ((((/\) :bool->bool->bool)
         ((((<=) :num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          (i :num))) ((((<=) :num->num->bool) (i :num)) (n :num))))
      ((P :num->bool) (i :num)))))))
 ((((=) :bool->bool->bool)
   ((((=) :num->num->bool)
     ((CARD :(num->bool)->num)
      ((GSPEC :(num->bool)->num->bool)
       (\(v :num).
        (((?) :(num->bool)->bool)
         (\(i :num).
          ((((SETSPEC :num->bool->num->bool) (v :num))
            ((((/\) :bool->bool->bool)
              ((((IN) :num->(num->bool)->bool) (i :num))
               ((((..) :num->num->num->bool)
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                (n :num)))) ((P :num->bool) (i :num)))) (i :num))))))))
    ((NUMERAL :num->num) (_0 :num))))
  (((!) :(num->bool)->bool)
   (\(i :num).
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((((<=) :num->num->bool)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (i :num)))
       ((((<=) :num->num->bool) (i :num)) (n :num))))
     (((~) :bool->bool) ((P :num->bool) (i :num)))))))) [1]
proof
  (!(x:num).
       ((1 <= (x:num) /\ (x:num) <= (n:num)) /\ (P:num->bool) (x:num)) =
       (1 <= (x:num) /\ (x:num) <= (n:num))) =
  (!(i:num).
       1 <= (i:num) /\ (i:num) <= (n:num) ==> (P:num->bool) (i:num)) /\
  (!(x:num).
       ~((1 <= (x:num) /\ (x:num) <= (n:num)) /\ (P:num->bool) (x:num))) =
  (!(i:num).
       1 <= (i:num) /\ (i:num) <= (n:num) ==> ~(P:num->bool) (i:num)) [2]
    by MESON_TAC [];
  ((((/\) :bool->bool->bool)
    ((((=) :bool->bool->bool)
      ((((=) :(num->bool)->(num->bool)->bool)
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(i :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              ((((/\) :bool->bool->bool)
                ((((IN) :num->(num->bool)->bool) (i :num))
                 ((((..) :num->num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (n :num)))) ((P :num->bool) (i :num)))) (i :num)))))))
       ((((..) :num->num->num->bool)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (n :num))))
     (((!) :(num->bool)->bool)
      (\(i :num).
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((((<=) :num->num->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            (i :num))) ((((<=) :num->num->bool) (i :num)) (n :num))))
        ((P :num->bool) (i :num)))))))
   ((((=) :bool->bool->bool)
     ((((=) :(num->bool)->(num->bool)->bool)
       ((GSPEC :(num->bool)->num->bool)
        (\(v :num).
         (((?) :(num->bool)->bool)
          (\(i :num).
           ((((SETSPEC :num->bool->num->bool) (v :num))
             ((((/\) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (i :num))
                ((((..) :num->num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 (n :num)))) ((P :num->bool) (i :num)))) (i :num)))))))
      (EMPTY :num->bool)))
    (((!) :(num->bool)->bool)
     (\(i :num).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((<=) :num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           (i :num))) ((((<=) :num->num->bool) (i :num)) (n :num))))
       (((~) :bool->bool) ((P :num->bool) (i :num)))))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; NOT_IN_EMPTY; IN_NUMSEG; IN_ELIM_THM]),2;
  ((((==>) :bool->bool->bool)
    ((((=) :bool->bool->bool)
      ((((=) :num->num->bool)
        ((CARD :(num->bool)->num)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(i :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((/\) :bool->bool->bool)
                 ((((IN) :num->(num->bool)->bool) (i :num))
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (n :num)))) ((P :num->bool) (i :num)))) (i :num))))))))
       (n :num)))
     ((((=) :(num->bool)->(num->bool)->bool)
       ((GSPEC :(num->bool)->num->bool)
        (\(v :num).
         (((?) :(num->bool)->bool)
          (\(i :num).
           ((((SETSPEC :num->bool->num->bool) (v :num))
             ((((/\) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (i :num))
                ((((..) :num->num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 (n :num)))) ((P :num->bool) (i :num)))) (i :num)))))))
      ((((..) :num->num->num->bool)
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (n :num)))))
   ((((/\) :bool->bool->bool)
     ((((=) :bool->bool->bool)
       ((((=) :(num->bool)->(num->bool)->bool)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(i :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((/\) :bool->bool->bool)
                 ((((IN) :num->(num->bool)->bool) (i :num))
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (n :num)))) ((P :num->bool) (i :num)))) (i :num)))))))
        ((((..) :num->num->num->bool)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (n :num))))
      (((!) :(num->bool)->bool)
       (\(i :num).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((<=) :num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (i :num))) ((((<=) :num->num->bool) (i :num)) (n :num))))
         ((P :num->bool) (i :num)))))))
    ((((=) :bool->bool->bool)
      ((((=) :(num->bool)->(num->bool)->bool)
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(i :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              ((((/\) :bool->bool->bool)
                ((((IN) :num->(num->bool)->bool) (i :num))
                 ((((..) :num->num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (n :num)))) ((P :num->bool) (i :num)))) (i :num)))))))
       (EMPTY :num->bool)))
     (((!) :(num->bool)->bool)
      (\(i :num).
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((((<=) :num->num->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            (i :num))) ((((<=) :num->num->bool) (i :num)) (n :num))))
        (((~) :bool->bool) ((P :num->bool) (i :num))))))))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN (K ALL_TAC)),3;
  ((((==>) :bool->bool->bool)
    ((((==>) :bool->bool->bool)
      ((((/\) :bool->bool->bool)
        ((FINITE :(num->bool)->bool)
         ((((..) :num->num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          (n :num))))
       ((((SUBSET) :(num->bool)->(num->bool)->bool)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(i :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((/\) :bool->bool->bool)
                 ((((IN) :num->(num->bool)->bool) (i :num))
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (n :num)))) ((P :num->bool) (i :num)))) (i :num)))))))
        ((((..) :num->num->num->bool)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (n :num)))))
     ((((=) :bool->bool->bool)
       ((((=) :num->num->bool)
         ((CARD :(num->bool)->num)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(i :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (i :num))
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (n :num)))) ((P :num->bool) (i :num)))) (i :num))))))))
        ((CARD :(num->bool)->num)
         ((((..) :num->num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          (n :num)))))
      ((((=) :(num->bool)->(num->bool)->bool)
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(i :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              ((((/\) :bool->bool->bool)
                ((((IN) :num->(num->bool)->bool) (i :num))
                 ((((..) :num->num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (n :num)))) ((P :num->bool) (i :num)))) (i :num)))))))
       ((((..) :num->num->num->bool)
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (n :num))))))
   ((((/\) :bool->bool->bool)
     ((((=) :bool->bool->bool)
       ((((=) :num->num->bool)
         ((CARD :(num->bool)->num)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(i :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (i :num))
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (n :num)))) ((P :num->bool) (i :num)))) (i :num))))))))
        (n :num)))
      (((!) :(num->bool)->bool)
       (\(i :num).
        ((((==>) :bool->bool->bool)
          ((((/\) :bool->bool->bool)
            ((((<=) :num->num->bool)
              ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
             (i :num))) ((((<=) :num->num->bool) (i :num)) (n :num))))
         ((P :num->bool) (i :num)))))))
    ((((=) :bool->bool->bool)
      ((((=) :(num->bool)->(num->bool)->bool)
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(i :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              ((((/\) :bool->bool->bool)
                ((((IN) :num->(num->bool)->bool) (i :num))
                 ((((..) :num->num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (n :num)))) ((P :num->bool) (i :num)))) (i :num)))))))
       (EMPTY :num->bool)))
     (((!) :(num->bool)->bool)
      (\(i :num).
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((((<=) :num->num->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            (i :num))) ((((<=) :num->num->bool) (i :num)) (n :num))))
        (((~) :bool->bool) ((P :num->bool) (i :num))))))))) [5]
    by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [FINITE_NUMSEG; SUBSET; IN_ELIM_THM; CARD_NUMSEG_1]),4;
  ((((/\) :bool->bool->bool)
    ((((=) :bool->bool->bool)
      ((((=) :num->num->bool)
        ((CARD :(num->bool)->num)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(i :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((/\) :bool->bool->bool)
                 ((((IN) :num->(num->bool)->bool) (i :num))
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (n :num)))) ((P :num->bool) (i :num)))) (i :num))))))))
       (n :num)))
     (((!) :(num->bool)->bool)
      (\(i :num).
       ((((==>) :bool->bool->bool)
         ((((/\) :bool->bool->bool)
           ((((<=) :num->num->bool)
             ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
            (i :num))) ((((<=) :num->num->bool) (i :num)) (n :num))))
        ((P :num->bool) (i :num)))))))
   ((((=) :bool->bool->bool)
     ((((=) :(num->bool)->(num->bool)->bool)
       ((GSPEC :(num->bool)->num->bool)
        (\(v :num).
         (((?) :(num->bool)->bool)
          (\(i :num).
           ((((SETSPEC :num->bool->num->bool) (v :num))
             ((((/\) :bool->bool->bool)
               ((((IN) :num->(num->bool)->bool) (i :num))
                ((((..) :num->num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 (n :num)))) ((P :num->bool) (i :num)))) (i :num)))))))
      (EMPTY :num->bool)))
    (((!) :(num->bool)->bool)
     (\(i :num).
      ((((==>) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((<=) :num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           (i :num))) ((((<=) :num->num->bool) (i :num)) (n :num))))
       (((~) :bool->bool) ((P :num->bool) (i :num)))))))) [6] by MIZ3_HOL_BRANCHES [] 1 (MP_TAC
  (ISPECL [parse_term "{i | i IN 1..n /\\ P i}"; parse_term "1..n"]
     SUBSET_CARD_EQ)),5;
qed
  by MIZ3_HOL_BRANCHES [] 1 (SIMP_TAC [CARD_EQ_0; FINITE_RESTRICT; FINITE_NUMSEG]),6;
|miz}));;

let VOTE_NOT_EQ = Miz3_inline.prove
 (`(!x. ~(x = A) <=> x = B) /\
   (!x. ~(x = B) <=> x = A)`,
  ("@binding:100/ballot.ml:161:4:VOTE_NOT_EQ:0", {miz|(!(x:vote). ~((x:vote) = (A:vote)) = (x:vote) = (B:vote)) /\
(!(x:vote). ~((x:vote) = (B:vote)) = (x:vote) = (A:vote)) [1] by MESON_TAC [vote_CASES; vote_DISTINCT];
|miz}));;

let FUNSPACE_FIXED = Miz3_inline.prove
 (`{f | f IN (s --> t) /\ (!i. i IN s ==> f i = a)} =
   if s = {} \/ a IN t then {(\i. if i IN s then a else @x. T)} else {}`,
  ("@binding:100/ballot.ml:166:4:FUNSPACE_FIXED:0", {miz|parameter t be ?146007->bool;
parameter s be ?146002->bool;
parameter a be ?146007;
{(f:?146002->?146007) | (f:?146002->?146007) IN
                        (s:?146002->bool) --> (t:?146007->bool) /\
                        (!(i:?146002).
                             (i:?146002) IN (s:?146002->bool)
                             ==> (f:?146002->?146007) (i:?146002) =
                                 (a:?146007))} =
(if (s:?146002->bool) = {} \/ (a:?146007) IN (t:?146007->bool)
 then {(\(i:?146002).
            if (i:?146002) IN (s:?146002->bool)
            then (a:?146007)
            else @(x:?146007). (T:bool))}
 else {}) [1]
proof
  !(x:?146002->?146007).
      ((x:?146002->?146007) IN
       {(f:?146002->?146007) | (f:?146002->?146007) IN
                               (s:?146002->bool) --> (t:?146007->bool) /\
                               (!(i:?146002).
                                    (i:?146002) IN (s:?146002->bool)
                                    ==> (f:?146002->?146007)
                                        (i:?146002) =
                                        (a:?146007))}) =
      ((x:?146002->?146007) IN
       (if (!(x:?146002). ~((x:?146002) IN (s:?146002->bool))) \/
           (a:?146007) IN (t:?146007->bool)
        then {(\(i:?146002).
                   if (i:?146002) IN (s:?146002->bool)
                   then (a:?146007)
                   else @(x:?146007). (T:bool))}
        else {})) [2]
  proof
    let x be ?146002->?146007;
    (!(x:?146002). ~((x:?146002) IN (s:?146002->bool))) \/
    (a:?146007) IN (t:?146007->bool)
    ==> ((x:?146002->?146007) IN
         {(f:?146002->?146007) | (f:?146002->?146007) IN
                                 (s:?146002->bool) -->
                                 (t:?146007->bool) /\
                                 (!(i:?146002).
                                      (i:?146002) IN (s:?146002->bool)
                                      ==> (f:?146002->?146007)
                                          (i:?146002) =
                                          (a:?146007))}) =
        ((x:?146002->?146007) IN
         {(\(i:?146002).
               if (i:?146002) IN (s:?146002->bool)
               then (a:?146007)
               else @(x:?146007). (T:bool))}) [3]
    proof
      assume (!(x:?146002). ~((x:?146002) IN (s:?146002->bool))) \/
             (a:?146007) IN (t:?146007->bool) [4];
      (((!(x':?146002).
             (x':?146002) IN (s:?146002->bool)
             ==> (x:?146002->?146007) (x':?146002) IN (t:?146007->bool)) /\
        (!(x':?146002).
             ~((x':?146002) IN (s:?146002->bool))
             ==> (x:?146002->?146007) (x':?146002) =
                 (@(y:?146007). (T:bool)))) /\
       (!(i:?146002).
            (i:?146002) IN (s:?146002->bool)
            ==> (x:?146002->?146007) (i:?146002) = (a:?146007))) =
      (!(x':?146002).
           (x:?146002->?146007) (x':?146002) =
           (if (x':?146002) IN (s:?146002->bool)
            then (a:?146007)
            else @(x:?146007). (T:bool))) [5]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),4;
      (((!(x':?146002).
             (x':?146002) IN (s:?146002->bool)
             ==> (x:?146002->?146007) (x':?146002) IN (t:?146007->bool)) /\
        (!(x':?146002).
             ~((x':?146002) IN (s:?146002->bool))
             ==> (x:?146002->?146007) (x':?146002) =
                 (@(y:?146007). (T:bool)))) /\
       (!(i:?146002).
            (i:?146002) IN (s:?146002->bool)
            ==> (x:?146002->?146007) (i:?146002) = (a:?146007))) =
      (x:?146002->?146007) =
      (\(i:?146002).
           if (i:?146002) IN (s:?146002->bool)
           then (a:?146007)
           else @(x:?146007). (T:bool)) [6]
        by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [FUN_EQ_THM]),4,5;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM; funspace; NOT_IN_EMPTY; IN_SING]),4,6;
    ~((!(x:?146002). ~((x:?146002) IN (s:?146002->bool))) \/
      (a:?146007) IN (t:?146007->bool))
    ==> ((x:?146002->?146007) IN
         {(f:?146002->?146007) | (f:?146002->?146007) IN
                                 (s:?146002->bool) -->
                                 (t:?146007->bool) /\
                                 (!(i:?146002).
                                      (i:?146002) IN (s:?146002->bool)
                                      ==> (f:?146002->?146007)
                                          (i:?146002) =
                                          (a:?146007))}) =
        ((x:?146002->?146007) IN {}) [7]
    proof
      assume ~((!(x:?146002). ~((x:?146002) IN (s:?146002->bool))) \/
               (a:?146007) IN (t:?146007->bool)) [8];
      ~(((!(x':?146002).
              (x':?146002) IN (s:?146002->bool)
              ==> (x:?146002->?146007) (x':?146002) IN
                  (t:?146007->bool)) /\
         (!(x':?146002).
              ~((x':?146002) IN (s:?146002->bool))
              ==> (x:?146002->?146007) (x':?146002) =
                  (@(y:?146007). (T:bool)))) /\
        (!(i:?146002).
             (i:?146002) IN (s:?146002->bool)
             ==> (x:?146002->?146007) (i:?146002) = (a:?146007))) [9]
        by MIZ3_HOL_CONTEXT [""] (ASM_MESON_TAC []),8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [IN_ELIM_THM; funspace; NOT_IN_EMPTY; IN_SING]),8,9;
  qed by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),3,7;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [EXTENSION; NOT_IN_EMPTY]),2;
|miz}));;

let COUNTING_LEMMA = Miz3_inline.prove
 (`CARD {f | f IN (1..(n+1) --> {A,B}) /\ P f} =
   CARD {f | f IN (1..n --> {A,B}) /\ P (\i. if i = n + 1 then A else f i)} +
   CARD {f | f IN (1..n --> {A,B}) /\ P (\i. if i = n + 1 then B else f i)}`,
  ("@binding:100/ballot.ml:174:4:COUNTING_LEMMA:0", {miz|parameter P be (num->vote)->bool;
parameter n be num;
(CARD:((num->vote)->bool)->num)
{(f:num->vote) | (f:num->vote) IN
                 1..(n:num) + 1 --> {(A:vote), (B:vote)} /\
                 (P:(num->vote)->bool) (f:num->vote)} =
(CARD:((num->vote)->bool)->num)
{(f:num->vote) | (f:num->vote) IN 1..(n:num) --> {(A:vote), (B:vote)} /\
                 (P:(num->vote)->bool)
                 (\(i:num).
                      if (i:num) = (n:num) + 1
                      then (A:vote)
                      else (f:num->vote) (i:num))} +
(CARD:((num->vote)->bool)->num)
{(f:num->vote) | (f:num->vote) IN 1..(n:num) --> {(A:vote), (B:vote)} /\
                 (P:(num->vote)->bool)
                 (\(i:num).
                      if (i:num) = (n:num) + 1
                      then (B:vote)
                      else (f:num->vote) (i:num))} [1]
proof
  (!(x:num->vote).
       ~(((x:num->vote) IN 1..(n:num) + 1 --> {(A:vote), (B:vote)} /\
          (x:num->vote) ((n:num) + 1) = (A:vote) /\
          (P:(num->vote)->bool) (x:num->vote)) /\
         (x:num->vote) IN 1..(n:num) + 1 --> {(A:vote), (B:vote)} /\
         (x:num->vote) ((n:num) + 1) = (B:vote) /\
         (P:(num->vote)->bool) (x:num->vote))) /\
  (!(x:num->vote).
       ((x:num->vote) IN 1..(n:num) + 1 --> {(A:vote), (B:vote)} /\
        (x:num->vote) ((n:num) + 1) = (A:vote) /\
        (P:(num->vote)->bool) (x:num->vote) \/
        (x:num->vote) IN 1..(n:num) + 1 --> {(A:vote), (B:vote)} /\
        (x:num->vote) ((n:num) + 1) = (B:vote) /\
        (P:(num->vote)->bool) (x:num->vote)) =
       ((x:num->vote) IN 1..(n:num) + 1 --> {(A:vote), (B:vote)} /\
        (P:(num->vote)->bool) (x:num->vote))) [2]
    by MESON_TAC [vote_CASES; vote_DISTINCT];
  ((((/\) :bool->bool->bool)
    (((!) :((num->vote)->bool)->bool)
     (\(x :num->vote).
      ((((=) :bool->bool->bool)
        ((((/\) :bool->bool->bool)
          ((((IN) :(num->vote)->((num->vote)->bool)->bool)
            (x :num->vote))
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))
                       ((((+) :num->num->num) (n :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :vote->vote->bool)
                      ((f :num->vote)
                       ((((+) :num->num->num) (n :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))) (A :vote)))
                   ((P :(num->vote)->bool) (f :num->vote)))))
                (f :num->vote))))))))
         ((((IN) :(num->vote)->((num->vote)->bool)->bool)
           (x :num->vote))
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))
                      ((((+) :num->num->num) (n :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :vote->vote->bool)
                     ((f :num->vote)
                      ((((+) :num->num->num) (n :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))))) (B :vote)))
                  ((P :(num->vote)->bool) (f :num->vote)))))
               (f :num->vote)))))))))
       ((((IN) :(num->vote)->((num->vote)->bool)->bool) (x :num->vote))
        (EMPTY :(num->vote)->bool))))))
   (((!) :((num->vote)->bool)->bool)
    (\(x :num->vote).
     ((((=) :bool->bool->bool)
       ((((\/) :bool->bool->bool)
         ((((IN) :(num->vote)->((num->vote)->bool)->bool)
           (x :num->vote))
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))
                      ((((+) :num->num->num) (n :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :vote->vote->bool)
                     ((f :num->vote)
                      ((((+) :num->num->num) (n :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))))) (A :vote)))
                  ((P :(num->vote)->bool) (f :num->vote)))))
               (f :num->vote))))))))
        ((((IN) :(num->vote)->((num->vote)->bool)->bool)
          (x :num->vote))
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :vote->vote->bool)
                    ((f :num->vote)
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))))) (B :vote)))
                 ((P :(num->vote)->bool) (f :num->vote)))))
              (f :num->vote)))))))))
      ((((IN) :(num->vote)->((num->vote)->bool)->bool) (x :num->vote))
       ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
        (\(v :num->vote).
         (((?) :((num->vote)->bool)->bool)
          (\(f :num->vote).
           ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
              (v :num->vote))
             ((((/\) :bool->bool->bool)
               ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                 (f :num->vote))
                ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   ((((+) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((INSERT) :vote->(vote->bool)->vote->bool)
                   (A :vote))
                  ((((INSERT) :vote->(vote->bool)->vote->bool)
                    (B :vote)) (EMPTY :vote->bool))))))
              ((P :(num->vote)->bool) (f :num->vote)))) (f :num->vote))))))))))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_ELIM_THM; NOT_IN_EMPTY]),2;
  ((((/\) :bool->bool->bool)
    ((FINITE :((num->vote)->bool)->bool)
     ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
      (\(v :num->vote).
       (((?) :((num->vote)->bool)->bool)
        (\(f :num->vote).
         ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
            (v :num->vote))
           ((((/\) :bool->bool->bool)
             ((((IN) :(num->vote)->((num->vote)->bool)->bool)
               (f :num->vote))
              ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                ((((..) :num->num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 ((((+) :num->num->num) (n :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((((INSERT) :vote->(vote->bool)->vote->bool) (A :vote))
                ((((INSERT) :vote->(vote->bool)->vote->bool) (B :vote))
                 (EMPTY :vote->bool))))))
            ((P :(num->vote)->bool) (f :num->vote)))) (f :num->vote))))))))
   ((((/\) :bool->bool->bool)
     ((((=) :((num->vote)->bool)->((num->vote)->bool)->bool)
       ((((INTER) :((num->vote)->bool)->((num->vote)->bool)->(num->vote)->bool)
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :vote->vote->bool)
                    ((f :num->vote)
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))))) (A :vote)))
                 ((P :(num->vote)->bool) (f :num->vote)))))
              (f :num->vote)))))))
        ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
         (\(v :num->vote).
          (((?) :((num->vote)->bool)->bool)
           (\(f :num->vote).
            ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
               (v :num->vote))
              ((((/\) :bool->bool->bool)
                ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                  (f :num->vote))
                 ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    ((((+) :num->num->num) (n :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((INSERT) :vote->(vote->bool)->vote->bool)
                    (A :vote))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (B :vote)) (EMPTY :vote->bool))))))
               ((((/\) :bool->bool->bool)
                 ((((=) :vote->vote->bool)
                   ((f :num->vote)
                    ((((+) :num->num->num) (n :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (B :vote))) ((P :(num->vote)->bool) (f :num->vote)))))
             (f :num->vote)))))))) (EMPTY :(num->vote)->bool)))
    ((((=) :((num->vote)->bool)->((num->vote)->bool)->bool)
      ((((UNION) :((num->vote)->bool)->((num->vote)->bool)->(num->vote)->bool)
        ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
         (\(v :num->vote).
          (((?) :((num->vote)->bool)->bool)
           (\(f :num->vote).
            ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
               (v :num->vote))
              ((((/\) :bool->bool->bool)
                ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                  (f :num->vote))
                 ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    ((((+) :num->num->num) (n :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((INSERT) :vote->(vote->bool)->vote->bool)
                    (A :vote))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (B :vote)) (EMPTY :vote->bool))))))
               ((((/\) :bool->bool->bool)
                 ((((=) :vote->vote->bool)
                   ((f :num->vote)
                    ((((+) :num->num->num) (n :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (A :vote))) ((P :(num->vote)->bool) (f :num->vote)))))
             (f :num->vote)))))))
       ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
        (\(v :num->vote).
         (((?) :((num->vote)->bool)->bool)
          (\(f :num->vote).
           ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
              (v :num->vote))
             ((((/\) :bool->bool->bool)
               ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                 (f :num->vote))
                ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   ((((+) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((INSERT) :vote->(vote->bool)->vote->bool)
                   (A :vote))
                  ((((INSERT) :vote->(vote->bool)->vote->bool)
                    (B :vote)) (EMPTY :vote->bool))))))
              ((((/\) :bool->bool->bool)
                ((((=) :vote->vote->bool)
                  ((f :num->vote)
                   ((((+) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (B :vote))) ((P :(num->vote)->bool) (f :num->vote)))))
            (f :num->vote))))))))
     ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
      (\(v :num->vote).
       (((?) :((num->vote)->bool)->bool)
        (\(f :num->vote).
         ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
            (v :num->vote))
           ((((/\) :bool->bool->bool)
             ((((IN) :(num->vote)->((num->vote)->bool)->bool)
               (f :num->vote))
              ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                ((((..) :num->num->num->bool)
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                 ((((+) :num->num->num) (n :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((((INSERT) :vote->(vote->bool)->vote->bool) (A :vote))
                ((((INSERT) :vote->(vote->bool)->vote->bool) (B :vote))
                 (EMPTY :vote->bool))))))
            ((P :(num->vote)->bool) (f :num->vote)))) (f :num->vote))))))))) [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FINITE_COUNTINGS; EXTENSION; IN_INTER; IN_UNION]),3;
  (CARD:((num->vote)->bool)->num)
  {(f:num->vote) | (f:num->vote) IN
                   1..(n:num) + 1 --> {(A:vote), (B:vote)} /\
                   (f:num->vote) ((n:num) + 1) = (A:vote) /\
                   (P:(num->vote)->bool) (f:num->vote)} +
  (CARD:((num->vote)->bool)->num)
  {(f:num->vote) | (f:num->vote) IN
                   1..(n:num) + 1 --> {(A:vote), (B:vote)} /\
                   (f:num->vote) ((n:num) + 1) = (B:vote) /\
                   (P:(num->vote)->bool) (f:num->vote)} =
  (CARD:((num->vote)->bool)->num)
  {(f:num->vote) | (f:num->vote) IN
                   1..(n:num) + 1 --> {(A:vote), (B:vote)} /\
                   (P:(num->vote)->bool) (f:num->vote)} [5]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC CARD_UNION_EQ),4;
  (CARD:((num->vote)->bool)->num)
  {(f:num->vote) | (f:num->vote) IN
                   1..(n:num) + 1 --> {(A:vote), (B:vote)} /\
                   (P:(num->vote)->bool) (f:num->vote)} =
  (CARD:((num->vote)->bool)->num)
  {(f:num->vote) | (f:num->vote) IN
                   1..(n:num) + 1 --> {(A:vote), (B:vote)} /\
                   (f:num->vote) ((n:num) + 1) = (A:vote) /\
                   (P:(num->vote)->bool) (f:num->vote)} +
  (CARD:((num->vote)->bool)->num)
  {(f:num->vote) | (f:num->vote) IN
                   1..(n:num) + 1 --> {(A:vote), (B:vote)} /\
                   (f:num->vote) ((n:num) + 1) = (B:vote) /\
                   (P:(num->vote)->bool) (f:num->vote)} [6]
    by MIZ3_HOL_BRANCHES [] 1 (CONV_TAC SYM_CONV),5;
  !(x:num->vote) (x':num).
      ~((x':num) IN 1..(n:num))
      ==> (P:(num->vote)->bool) (x:num->vote)
      ==> (x:num->vote) ((n:num) + 1) = (A:vote)
      ==> (!(x':num).
               ~((x':num) = (n:num) + 1 \/ (x':num) IN 1..(n:num))
               ==> (x:num->vote) (x':num) = (@(y:vote). (T:bool)))
      ==> (if (x':num) = (n:num) + 1
           then @(x:vote). (T:bool)
           else (x:num->vote) (x':num)) =
          (@(y:vote). (T:bool)) [7]
  proof
    let x be num->vote;
    let x' be num;
    assume ~((x':num) IN 1..(n:num)) [8];
    assume (P:(num->vote)->bool) (x:num->vote) [9];
    assume (x:num->vote) ((n:num) + 1) = (A:vote) [10];
    assume !(x':num).
               ~((x':num) = (n:num) + 1 \/ (x':num) IN 1..(n:num))
               ==> (x:num->vote) (x':num) = (@(y:vote). (T:bool)) [11];
    (if (x':num) = (n:num) + 1
     then @(x:vote). (T:bool)
     else (x:num->vote) (x':num)) =
    (@(y:vote). (T:bool)) [12]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [ADD1_NOT_IN_NUMSEG]),11,10,9,8;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (TRY
  (FIRST_X_ASSUM
     ((o) MATCH_MP_TAC
        (MATCH_MP (MESON [] (parse_term "P x ==> x = y ==> P y")))))),11,10,9,8,12;
  !(x:num->vote).
      (P:(num->vote)->bool) (x:num->vote)
      ==> (x:num->vote) ((n:num) + 1) = (A:vote)
      ==> (!(x':num).
               ~((x':num) = (n:num) + 1 \/ (x':num) IN 1..(n:num))
               ==> (x:num->vote) (x':num) = (@(y:vote). (T:bool)))
      ==> (P:(num->vote)->bool)
          (\(i:num).
               if (i:num) = (n:num) + 1
               then (A:vote)
               else if (i:num) = (n:num) + 1
                    then @(x:vote). (T:bool)
                    else (x:num->vote) (i:num)) [13]
  proof
    let x be num->vote;
    assume (P:(num->vote)->bool) (x:num->vote) [14];
    assume (x:num->vote) ((n:num) + 1) = (A:vote) [15];
    assume !(x':num).
               ~((x':num) = (n:num) + 1 \/ (x':num) IN 1..(n:num))
               ==> (x:num->vote) (x':num) = (@(y:vote). (T:bool)) [16];
    !(x':num).
        (x:num->vote) (x':num) =
        (\(i:num).
             if (i:num) = (n:num) + 1
             then (A:vote)
             else if (i:num) = (n:num) + 1
                  then @(x:vote). (T:bool)
                  else (x:num->vote) (i:num))
        (x':num) [17]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [ADD1_NOT_IN_NUMSEG])),16,15;
    (x:num->vote) =
    (\(i:num).
         if (i:num) = (n:num) + 1
         then (A:vote)
         else if (i:num) = (n:num) + 1
              then @(x:vote). (T:bool)
              else (x:num->vote) (i:num)) [18]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (TRY (GEN_REWRITE_TAC I [FUN_EQ_THM])),16,15,17;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRY
  (FIRST_X_ASSUM
     ((o) MATCH_MP_TAC
        (MATCH_MP (MESON [] (parse_term "P x ==> x = y ==> P y")))))),16,15,14,18;
  !(x:num->vote).
      (P:(num->vote)->bool) (x:num->vote)
      ==> (x:num->vote) ((n:num) + 1) = (A:vote)
      ==> (!(x':num).
               ~((x':num) = (n:num) + 1 \/ (x':num) IN 1..(n:num))
               ==> (x:num->vote) (x':num) = (@(y:vote). (T:bool)))
      ==> (\(i:num).
               if (i:num) = (n:num) + 1
               then (A:vote)
               else if (i:num) = (n:num) + 1
                    then @(x:vote). (T:bool)
                    else (x:num->vote) (i:num)) =
          (x:num->vote) [19]
  proof
    let x be num->vote;
    assume (P:(num->vote)->bool) (x:num->vote) [20];
    assume (x:num->vote) ((n:num) + 1) = (A:vote) [21];
    assume !(x':num).
               ~((x':num) = (n:num) + 1 \/ (x':num) IN 1..(n:num))
               ==> (x:num->vote) (x':num) = (@(y:vote). (T:bool)) [22];
    !(x':num).
        (\(i:num).
             if (i:num) = (n:num) + 1
             then (A:vote)
             else if (i:num) = (n:num) + 1
                  then @(x:vote). (T:bool)
                  else (x:num->vote) (i:num))
        (x':num) =
        (x:num->vote) (x':num) [23]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [ADD1_NOT_IN_NUMSEG])),22,21,20;
    (\(i:num).
         if (i:num) = (n:num) + 1
         then (A:vote)
         else if (i:num) = (n:num) + 1
              then @(x:vote). (T:bool)
              else (x:num->vote) (i:num)) =
    (x:num->vote) [24]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRY (GEN_REWRITE_TAC I [FUN_EQ_THM])),22,21,20,23;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRY
  (FIRST_X_ASSUM
     ((o) MATCH_MP_TAC
        (MATCH_MP (MESON [] (parse_term "P x ==> x = y ==> P y")))))),22,21,20,24;
  !(y:num->vote) (x:num).
      ~((x:num) = (n:num) + 1 \/ (x:num) IN 1..(n:num))
      ==> (P:(num->vote)->bool)
          (\(i:num).
               if (i:num) = (n:num) + 1
               then (A:vote)
               else (y:num->vote) (i:num))
      ==> (!(x:num).
               ~((x:num) IN 1..(n:num))
               ==> (y:num->vote) (x:num) = (@(y:vote). (T:bool)))
      ==> (if (x:num) = (n:num) + 1
           then (A:vote)
           else (y:num->vote) (x:num)) =
          (@(y:vote). (T:bool)) [25]
  proof
    let y be num->vote;
    let x be num;
    assume ~((x:num) = (n:num) + 1 \/ (x:num) IN 1..(n:num)) [26];
    assume (P:(num->vote)->bool)
           (\(i:num).
                if (i:num) = (n:num) + 1
                then (A:vote)
                else (y:num->vote) (i:num)) [27];
    assume !(x:num).
               ~((x:num) IN 1..(n:num))
               ==> (y:num->vote) (x:num) = (@(y:vote). (T:bool)) [28];
    (if (x:num) = (n:num) + 1 then (A:vote) else (y:num->vote) (x:num)) =
    (@(y:vote). (T:bool)) [29]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [ADD1_NOT_IN_NUMSEG]),28,27,26;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRY
  (FIRST_X_ASSUM
     ((o) MATCH_MP_TAC
        (MATCH_MP (MESON [] (parse_term "P x ==> x = y ==> P y")))))),28,27,26,29;
  !(y:num->vote).
      (P:(num->vote)->bool)
      (\(i:num).
           if (i:num) = (n:num) + 1
           then (A:vote)
           else (y:num->vote) (i:num))
      ==> (!(x:num).
               ~((x:num) IN 1..(n:num))
               ==> (y:num->vote) (x:num) = (@(y:vote). (T:bool)))
      ==> (P:(num->vote)->bool)
          (\(i:num).
               if (i:num) = (n:num) + 1
               then (A:vote)
               else (y:num->vote) (i:num)) [30]
  proof
    let y be num->vote;
    assume (P:(num->vote)->bool)
           (\(i:num).
                if (i:num) = (n:num) + 1
                then (A:vote)
                else (y:num->vote) (i:num)) [31];
    assume !(x:num).
               ~((x:num) IN 1..(n:num))
               ==> (y:num->vote) (x:num) = (@(y:vote). (T:bool)) [32];
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (TRY
  (FIRST_X_ASSUM
     ((o) MATCH_MP_TAC
        (MATCH_MP (MESON [] (parse_term "P x ==> x = y ==> P y")))))),32,31,31;
  !(y:num->vote).
      (P:(num->vote)->bool)
      (\(i:num).
           if (i:num) = (n:num) + 1
           then (A:vote)
           else (y:num->vote) (i:num))
      ==> (!(x:num).
               ~((x:num) IN 1..(n:num))
               ==> (y:num->vote) (x:num) = (@(y:vote). (T:bool)))
      ==> (\(i:num).
               if (i:num) = (n:num) + 1
               then @(x:vote). (T:bool)
               else if (i:num) = (n:num) + 1
                    then (A:vote)
                    else (y:num->vote) (i:num)) =
          (y:num->vote) [33]
  proof
    let y be num->vote;
    assume (P:(num->vote)->bool)
           (\(i:num).
                if (i:num) = (n:num) + 1
                then (A:vote)
                else (y:num->vote) (i:num)) [34];
    assume !(x:num).
               ~((x:num) IN 1..(n:num))
               ==> (y:num->vote) (x:num) = (@(y:vote). (T:bool)) [35];
    !(x:num).
        (\(i:num).
             if (i:num) = (n:num) + 1
             then @(x:vote). (T:bool)
             else if (i:num) = (n:num) + 1
                  then (A:vote)
                  else (y:num->vote) (i:num))
        (x:num) =
        (y:num->vote) (x:num) [36]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [ADD1_NOT_IN_NUMSEG])),35,34;
    (\(i:num).
         if (i:num) = (n:num) + 1
         then @(x:vote). (T:bool)
         else if (i:num) = (n:num) + 1
              then (A:vote)
              else (y:num->vote) (i:num)) =
    (y:num->vote) [37]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (TRY (GEN_REWRITE_TAC I [FUN_EQ_THM])),35,34,36;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (TRY
  (FIRST_X_ASSUM
     ((o) MATCH_MP_TAC
        (MATCH_MP (MESON [] (parse_term "P x ==> x = y ==> P y")))))),35,34,37;
  (!(x:num->vote).
       (!(x':num).
            ~((x':num) = (n:num) + 1 \/ (x':num) IN 1..(n:num))
            ==> (x:num->vote) (x':num) = (@(y:vote). (T:bool))) /\
       (x:num->vote) ((n:num) + 1) = (A:vote) /\
       (P:(num->vote)->bool) (x:num->vote)
       ==> ((!(x':num).
                 ~((x':num) IN 1..(n:num))
                 ==> (if (x':num) = (n:num) + 1
                      then @(x:vote). (T:bool)
                      else (x:num->vote) (x':num)) =
                     (@(y:vote). (T:bool))) /\
            (P:(num->vote)->bool)
            (\(i:num).
                 if (i:num) = (n:num) + 1
                 then (A:vote)
                 else if (i:num) = (n:num) + 1
                      then @(x:vote). (T:bool)
                      else (x:num->vote) (i:num))) /\
           (\(i:num).
                if (i:num) = (n:num) + 1
                then (A:vote)
                else if (i:num) = (n:num) + 1
                     then @(x:vote). (T:bool)
                     else (x:num->vote) (i:num)) =
           (x:num->vote)) /\
  (!(y:num->vote).
       (!(x:num).
            ~((x:num) IN 1..(n:num))
            ==> (y:num->vote) (x:num) = (@(y:vote). (T:bool))) /\
       (P:(num->vote)->bool)
       (\(i:num).
            if (i:num) = (n:num) + 1
            then (A:vote)
            else (y:num->vote) (i:num))
       ==> ((!(x:num).
                 ~((x:num) = (n:num) + 1 \/ (x:num) IN 1..(n:num))
                 ==> (if (x:num) = (n:num) + 1
                      then (A:vote)
                      else (y:num->vote) (x:num)) =
                     (@(y:vote). (T:bool))) /\
            (P:(num->vote)->bool)
            (\(i:num).
                 if (i:num) = (n:num) + 1
                 then (A:vote)
                 else (y:num->vote) (i:num))) /\
           (\(i:num).
                if (i:num) = (n:num) + 1
                then @(x:vote). (T:bool)
                else if (i:num) = (n:num) + 1
                     then (A:vote)
                     else (y:num->vote) (i:num)) =
           (y:num->vote)) [38]
    by MIZ3_HOL_BRANCHES [] 6 (REPEAT STRIP_TAC),7,13,19,25,30,33;
  (!(x:num->vote).
       (!(x':num).
            ~((x':num) IN 1..(n:num) + 1)
            ==> (x:num->vote) (x':num) = (@(y:vote). (T:bool))) /\
       (x:num->vote) ((n:num) + 1) = (A:vote) /\
       (P:(num->vote)->bool) (x:num->vote)
       ==> ((!(x':num).
                 ~((x':num) IN 1..(n:num))
                 ==> (if (x':num) = (n:num) + 1
                      then @(x:vote). (T:bool)
                      else (x:num->vote) (x':num)) =
                     (@(y:vote). (T:bool))) /\
            (P:(num->vote)->bool)
            (\(i:num).
                 if (i:num) = (n:num) + 1
                 then (A:vote)
                 else if (i:num) = (n:num) + 1
                      then @(x:vote). (T:bool)
                      else (x:num->vote) (i:num))) /\
           (\(i:num).
                if (i:num) = (n:num) + 1
                then (A:vote)
                else if (i:num) = (n:num) + 1
                     then @(x:vote). (T:bool)
                     else (x:num->vote) (i:num)) =
           (x:num->vote)) /\
  (!(y:num->vote).
       (!(x:num).
            ~((x:num) IN 1..(n:num))
            ==> (y:num->vote) (x:num) = (@(y:vote). (T:bool))) /\
       (P:(num->vote)->bool)
       (\(i:num).
            if (i:num) = (n:num) + 1
            then (A:vote)
            else (y:num->vote) (i:num))
       ==> ((!(x:num).
                 ~((x:num) IN 1..(n:num) + 1)
                 ==> (if (x:num) = (n:num) + 1
                      then (A:vote)
                      else (y:num->vote) (x:num)) =
                     (@(y:vote). (T:bool))) /\
            (P:(num->vote)->bool)
            (\(i:num).
                 if (i:num) = (n:num) + 1
                 then (A:vote)
                 else (y:num->vote) (i:num))) /\
           (\(i:num).
                if (i:num) = (n:num) + 1
                then @(x:vote). (T:bool)
                else if (i:num) = (n:num) + 1
                     then (A:vote)
                     else (y:num->vote) (i:num)) =
           (y:num->vote)) [39]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NUMSEG_1_CLAUSES; IN_INSERT]),38;
  ((((/\) :bool->bool->bool)
    (((!) :((num->vote)->bool)->bool)
     (\(x :num->vote).
      ((((==>) :bool->bool->bool)
        ((((IN) :(num->vote)->((num->vote)->bool)->bool)
          (x :num->vote))
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :vote->vote->bool)
                    ((f :num->vote)
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))))) (A :vote)))
                 ((P :(num->vote)->bool) (f :num->vote)))))
              (f :num->vote))))))))
       ((((/\) :bool->bool->bool)
         ((((IN) :(num->vote)->((num->vote)->bool)->bool)
           (\(i :num).
            ((((COND :bool->vote->vote->vote)
               ((((=) :num->num->bool) (i :num))
                ((((+) :num->num->num) (n :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              (((@) :(vote->bool)->vote) (\(x :vote). (T :bool))))
             ((x :num->vote) (i :num)))))
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((P :(num->vote)->bool)
                  (\(i :num).
                   ((((COND :bool->vote->vote->vote)
                      ((((=) :num->num->bool) (i :num))
                       ((((+) :num->num->num) (n :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))) (A :vote))
                    ((f :num->vote) (i :num))))))) (f :num->vote))))))))
        ((((=) :(num->vote)->(num->vote)->bool)
          (\(i :num).
           ((((COND :bool->vote->vote->vote)
              ((((=) :num->num->bool) (i :num))
               ((((+) :num->num->num) (n :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             (A :vote))
            ((((COND :bool->vote->vote->vote)
               ((((=) :num->num->bool) (i :num))
                ((((+) :num->num->num) (n :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              (((@) :(vote->bool)->vote) (\(x :vote). (T :bool))))
             ((x :num->vote) (i :num)))))) (x :num->vote)))))))
   (((!) :((num->vote)->bool)->bool)
    (\(y :num->vote).
     ((((==>) :bool->bool->bool)
       ((((IN) :(num->vote)->((num->vote)->bool)->bool) (y :num->vote))
        ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
         (\(v :num->vote).
          (((?) :((num->vote)->bool)->bool)
           (\(f :num->vote).
            ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
               (v :num->vote))
              ((((/\) :bool->bool->bool)
                ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                  (f :num->vote))
                 ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (n :num)))
                  ((((INSERT) :vote->(vote->bool)->vote->bool)
                    (A :vote))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (B :vote)) (EMPTY :vote->bool))))))
               ((P :(num->vote)->bool)
                (\(i :num).
                 ((((COND :bool->vote->vote->vote)
                    ((((=) :num->num->bool) (i :num))
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))))) (A :vote))
                  ((f :num->vote) (i :num))))))) (f :num->vote))))))))
      ((((/\) :bool->bool->bool)
        ((((IN) :(num->vote)->((num->vote)->bool)->bool)
          (\(i :num).
           ((((COND :bool->vote->vote->vote)
              ((((=) :num->num->bool) (i :num))
               ((((+) :num->num->num) (n :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             (A :vote)) ((y :num->vote) (i :num)))))
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :vote->vote->bool)
                    ((f :num->vote)
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))))) (A :vote)))
                 ((P :(num->vote)->bool) (f :num->vote)))))
              (f :num->vote))))))))
       ((((=) :(num->vote)->(num->vote)->bool)
         (\(i :num).
          ((((COND :bool->vote->vote->vote)
             ((((=) :num->num->bool) (i :num))
              ((((+) :num->num->num) (n :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            (((@) :(vote->bool)->vote) (\(x :vote). (T :bool))))
           ((((COND :bool->vote->vote->vote)
              ((((=) :num->num->bool) (i :num))
               ((((+) :num->num->num) (n :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             (A :vote)) ((y :num->vote) (i :num)))))) (y :num->vote))))))) [40]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_ELIM_THM; funspace; GSYM UNIV_VOTE; IN_UNIV]),39;
  ((((/\) :bool->bool->bool)
    ((((\/) :bool->bool->bool)
      ((FINITE :((num->vote)->bool)->bool)
       ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
        (\(v :num->vote).
         (((?) :((num->vote)->bool)->bool)
          (\(f :num->vote).
           ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
              (v :num->vote))
             ((((/\) :bool->bool->bool)
               ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                 (f :num->vote))
                ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   ((((+) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((INSERT) :vote->(vote->bool)->vote->bool)
                   (A :vote))
                  ((((INSERT) :vote->(vote->bool)->vote->bool)
                    (B :vote)) (EMPTY :vote->bool))))))
              ((((/\) :bool->bool->bool)
                ((((=) :vote->vote->bool)
                  ((f :num->vote)
                   ((((+) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (A :vote))) ((P :(num->vote)->bool) (f :num->vote)))))
            (f :num->vote))))))))
     ((FINITE :((num->vote)->bool)->bool)
      ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
       (\(v :num->vote).
        (((?) :((num->vote)->bool)->bool)
         (\(f :num->vote).
          ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
             (v :num->vote))
            ((((/\) :bool->bool->bool)
              ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                (f :num->vote))
               ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                 ((((..) :num->num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (n :num)))
                ((((INSERT) :vote->(vote->bool)->vote->bool) (A :vote))
                 ((((INSERT) :vote->(vote->bool)->vote->bool)
                   (B :vote)) (EMPTY :vote->bool))))))
             ((P :(num->vote)->bool)
              (\(i :num).
               ((((COND :bool->vote->vote->vote)
                  ((((=) :num->num->bool) (i :num))
                   ((((+) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (A :vote)) ((f :num->vote) (i :num)))))))
           (f :num->vote)))))))))
   ((((/\) :bool->bool->bool)
     (((!) :((num->vote)->bool)->bool)
      (\(x :num->vote).
       ((((==>) :bool->bool->bool)
         ((((IN) :(num->vote)->((num->vote)->bool)->bool)
           (x :num->vote))
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))
                      ((((+) :num->num->num) (n :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :vote->vote->bool)
                     ((f :num->vote)
                      ((((+) :num->num->num) (n :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))))) (A :vote)))
                  ((P :(num->vote)->bool) (f :num->vote)))))
               (f :num->vote))))))))
        ((((/\) :bool->bool->bool)
          ((((IN) :(num->vote)->((num->vote)->bool)->bool)
            ((\(f :num->vote).
              (\(i :num).
               ((((COND :bool->vote->vote->vote)
                  ((((=) :num->num->bool) (i :num))
                   ((((+) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((@) :(vote->bool)->vote) (\(x :vote). (T :bool))))
                ((f :num->vote) (i :num))))) (x :num->vote)))
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num)))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((P :(num->vote)->bool)
                   (\(i :num).
                    ((((COND :bool->vote->vote->vote)
                       ((((=) :num->num->bool) (i :num))
                        ((((+) :num->num->num) (n :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))) (A :vote))
                     ((f :num->vote) (i :num))))))) (f :num->vote))))))))
         ((((=) :(num->vote)->(num->vote)->bool)
           ((\(f :num->vote).
             (\(i :num).
              ((((COND :bool->vote->vote->vote)
                 ((((=) :num->num->bool) (i :num))
                  ((((+) :num->num->num) (n :num))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                (A :vote)) ((f :num->vote) (i :num)))))
            ((\(f :num->vote).
              (\(i :num).
               ((((COND :bool->vote->vote->vote)
                  ((((=) :num->num->bool) (i :num))
                   ((((+) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((@) :(vote->bool)->vote) (\(x :vote). (T :bool))))
                ((f :num->vote) (i :num))))) (x :num->vote))))
          (x :num->vote)))))))
    (((!) :((num->vote)->bool)->bool)
     (\(y :num->vote).
      ((((==>) :bool->bool->bool)
        ((((IN) :(num->vote)->((num->vote)->bool)->bool)
          (y :num->vote))
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num)))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((P :(num->vote)->bool)
                 (\(i :num).
                  ((((COND :bool->vote->vote->vote)
                     ((((=) :num->num->bool) (i :num))
                      ((((+) :num->num->num) (n :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))))) (A :vote))
                   ((f :num->vote) (i :num))))))) (f :num->vote))))))))
       ((((/\) :bool->bool->bool)
         ((((IN) :(num->vote)->((num->vote)->bool)->bool)
           ((\(f :num->vote).
             (\(i :num).
              ((((COND :bool->vote->vote->vote)
                 ((((=) :num->num->bool) (i :num))
                  ((((+) :num->num->num) (n :num))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                (A :vote)) ((f :num->vote) (i :num))))) (y :num->vote)))
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))
                      ((((+) :num->num->num) (n :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :vote->vote->bool)
                     ((f :num->vote)
                      ((((+) :num->num->num) (n :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))))) (A :vote)))
                  ((P :(num->vote)->bool) (f :num->vote)))))
               (f :num->vote))))))))
        ((((=) :(num->vote)->(num->vote)->bool)
          ((\(f :num->vote).
            (\(i :num).
             ((((COND :bool->vote->vote->vote)
                ((((=) :num->num->bool) (i :num))
                 ((((+) :num->num->num) (n :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               (((@) :(vote->bool)->vote) (\(x :vote). (T :bool))))
              ((f :num->vote) (i :num)))))
           ((\(f :num->vote).
             (\(i :num).
              ((((COND :bool->vote->vote->vote)
                 ((((=) :num->num->bool) (i :num))
                  ((((+) :num->num->num) (n :num))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                (A :vote)) ((f :num->vote) (i :num))))) (y :num->vote))))
         (y :num->vote)))))))) [41]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FINITE_COUNTINGS])),40;
  (((?) :(((num->vote)->num->vote)->bool)->bool)
   (\(g :(num->vote)->num->vote).
    ((((/\) :bool->bool->bool)
      ((((\/) :bool->bool->bool)
        ((FINITE :((num->vote)->bool)->bool)
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :vote->vote->bool)
                    ((f :num->vote)
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))))) (A :vote)))
                 ((P :(num->vote)->bool) (f :num->vote)))))
              (f :num->vote))))))))
       ((FINITE :((num->vote)->bool)->bool)
        ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
         (\(v :num->vote).
          (((?) :((num->vote)->bool)->bool)
           (\(f :num->vote).
            ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
               (v :num->vote))
              ((((/\) :bool->bool->bool)
                ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                  (f :num->vote))
                 ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (n :num)))
                  ((((INSERT) :vote->(vote->bool)->vote->bool)
                    (A :vote))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (B :vote)) (EMPTY :vote->bool))))))
               ((P :(num->vote)->bool)
                (\(i :num).
                 ((((COND :bool->vote->vote->vote)
                    ((((=) :num->num->bool) (i :num))
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))))) (A :vote))
                  ((f :num->vote) (i :num))))))) (f :num->vote)))))))))
     ((((/\) :bool->bool->bool)
       (((!) :((num->vote)->bool)->bool)
        (\(x :num->vote).
         ((((==>) :bool->bool->bool)
           ((((IN) :(num->vote)->((num->vote)->bool)->bool)
             (x :num->vote))
            ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
             (\(v :num->vote).
              (((?) :((num->vote)->bool)->bool)
               (\(f :num->vote).
                ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                   (v :num->vote))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                      (f :num->vote))
                     ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))
                        ((((+) :num->num->num) (n :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (A :vote))
                       ((((INSERT) :vote->(vote->bool)->vote->bool)
                         (B :vote)) (EMPTY :vote->bool))))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :vote->vote->bool)
                       ((f :num->vote)
                        ((((+) :num->num->num) (n :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))) (A :vote)))
                    ((P :(num->vote)->bool) (f :num->vote)))))
                 (f :num->vote))))))))
          ((((/\) :bool->bool->bool)
            ((((IN) :(num->vote)->((num->vote)->bool)->bool)
              ((\(f :num->vote).
                (\(i :num).
                 ((((COND :bool->vote->vote->vote)
                    ((((=) :num->num->bool) (i :num))
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   (((@) :(vote->bool)->vote) (\(x :vote). (T :bool))))
                  ((f :num->vote) (i :num))))) (x :num->vote)))
             ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
              (\(v :num->vote).
               (((?) :((num->vote)->bool)->bool)
                (\(f :num->vote).
                 ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                    (v :num->vote))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                       (f :num->vote))
                      ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (n :num)))
                       ((((INSERT) :vote->(vote->bool)->vote->bool)
                         (A :vote))
                        ((((INSERT) :vote->(vote->bool)->vote->bool)
                          (B :vote)) (EMPTY :vote->bool))))))
                    ((P :(num->vote)->bool)
                     (\(i :num).
                      ((((COND :bool->vote->vote->vote)
                         ((((=) :num->num->bool) (i :num))
                          ((((+) :num->num->num) (n :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))) (A :vote))
                       ((f :num->vote) (i :num))))))) (f :num->vote))))))))
           ((((=) :(num->vote)->(num->vote)->bool)
             ((g :(num->vote)->num->vote)
              ((\(f :num->vote).
                (\(i :num).
                 ((((COND :bool->vote->vote->vote)
                    ((((=) :num->num->bool) (i :num))
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   (((@) :(vote->bool)->vote) (\(x :vote). (T :bool))))
                  ((f :num->vote) (i :num))))) (x :num->vote))))
            (x :num->vote)))))))
      (((!) :((num->vote)->bool)->bool)
       (\(y :num->vote).
        ((((==>) :bool->bool->bool)
          ((((IN) :(num->vote)->((num->vote)->bool)->bool)
            (y :num->vote))
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num)))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((P :(num->vote)->bool)
                   (\(i :num).
                    ((((COND :bool->vote->vote->vote)
                       ((((=) :num->num->bool) (i :num))
                        ((((+) :num->num->num) (n :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))) (A :vote))
                     ((f :num->vote) (i :num))))))) (f :num->vote))))))))
         ((((/\) :bool->bool->bool)
           ((((IN) :(num->vote)->((num->vote)->bool)->bool)
             ((g :(num->vote)->num->vote) (y :num->vote)))
            ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
             (\(v :num->vote).
              (((?) :((num->vote)->bool)->bool)
               (\(f :num->vote).
                ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                   (v :num->vote))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                      (f :num->vote))
                     ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))
                        ((((+) :num->num->num) (n :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (A :vote))
                       ((((INSERT) :vote->(vote->bool)->vote->bool)
                         (B :vote)) (EMPTY :vote->bool))))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :vote->vote->bool)
                       ((f :num->vote)
                        ((((+) :num->num->num) (n :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))) (A :vote)))
                    ((P :(num->vote)->bool) (f :num->vote)))))
                 (f :num->vote))))))))
          ((((=) :(num->vote)->(num->vote)->bool)
            ((\(f :num->vote).
              (\(i :num).
               ((((COND :bool->vote->vote->vote)
                  ((((=) :num->num->bool) (i :num))
                   ((((+) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((@) :(vote->bool)->vote) (\(x :vote). (T :bool))))
                ((f :num->vote) (i :num)))))
             ((g :(num->vote)->num->vote) (y :num->vote))))
           (y :num->vote)))))))))) [42]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "\\f i. if i = n + 1 then A else f i"))),41;
  (((?) :(((num->vote)->num->vote)->bool)->bool)
   (\(f :(num->vote)->num->vote).
    (((?) :(((num->vote)->num->vote)->bool)->bool)
     (\(g :(num->vote)->num->vote).
      ((((/\) :bool->bool->bool)
        ((((\/) :bool->bool->bool)
          ((FINITE :((num->vote)->bool)->bool)
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))
                       ((((+) :num->num->num) (n :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :vote->vote->bool)
                      ((f :num->vote)
                       ((((+) :num->num->num) (n :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))) (A :vote)))
                   ((P :(num->vote)->bool) (f :num->vote)))))
                (f :num->vote))))))))
         ((FINITE :((num->vote)->bool)->bool)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((P :(num->vote)->bool)
                  (\(i :num).
                   ((((COND :bool->vote->vote->vote)
                      ((((=) :num->num->bool) (i :num))
                       ((((+) :num->num->num) (n :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))) (A :vote))
                    ((f :num->vote) (i :num))))))) (f :num->vote)))))))))
       ((((/\) :bool->bool->bool)
         (((!) :((num->vote)->bool)->bool)
          (\(x :num->vote).
           ((((==>) :bool->bool->bool)
             ((((IN) :(num->vote)->((num->vote)->bool)->bool)
               (x :num->vote))
              ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
               (\(v :num->vote).
                (((?) :((num->vote)->bool)->bool)
                 (\(f :num->vote).
                  ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                     (v :num->vote))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                        (f :num->vote))
                       ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                         ((((..) :num->num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))
                          ((((+) :num->num->num) (n :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((((INSERT) :vote->(vote->bool)->vote->bool)
                          (A :vote))
                         ((((INSERT) :vote->(vote->bool)->vote->bool)
                           (B :vote)) (EMPTY :vote->bool))))))
                     ((((/\) :bool->bool->bool)
                       ((((=) :vote->vote->bool)
                         ((f :num->vote)
                          ((((+) :num->num->num) (n :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))) (A :vote)))
                      ((P :(num->vote)->bool) (f :num->vote)))))
                   (f :num->vote))))))))
            ((((/\) :bool->bool->bool)
              ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                ((f :(num->vote)->num->vote) (x :num->vote)))
               ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
                (\(v :num->vote).
                 (((?) :((num->vote)->bool)->bool)
                  (\(f :num->vote).
                   ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                      (v :num->vote))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                         (f :num->vote))
                        ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                          ((((..) :num->num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (n :num)))
                         ((((INSERT) :vote->(vote->bool)->vote->bool)
                           (A :vote))
                          ((((INSERT) :vote->(vote->bool)->vote->bool)
                            (B :vote)) (EMPTY :vote->bool))))))
                      ((P :(num->vote)->bool)
                       (\(i :num).
                        ((((COND :bool->vote->vote->vote)
                           ((((=) :num->num->bool) (i :num))
                            ((((+) :num->num->num) (n :num))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          (A :vote)) ((f :num->vote) (i :num)))))))
                    (f :num->vote))))))))
             ((((=) :(num->vote)->(num->vote)->bool)
               ((g :(num->vote)->num->vote)
                ((f :(num->vote)->num->vote) (x :num->vote))))
              (x :num->vote)))))))
        (((!) :((num->vote)->bool)->bool)
         (\(y :num->vote).
          ((((==>) :bool->bool->bool)
            ((((IN) :(num->vote)->((num->vote)->bool)->bool)
              (y :num->vote))
             ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
              (\(v :num->vote).
               (((?) :((num->vote)->bool)->bool)
                (\(f :num->vote).
                 ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                    (v :num->vote))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                       (f :num->vote))
                      ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (n :num)))
                       ((((INSERT) :vote->(vote->bool)->vote->bool)
                         (A :vote))
                        ((((INSERT) :vote->(vote->bool)->vote->bool)
                          (B :vote)) (EMPTY :vote->bool))))))
                    ((P :(num->vote)->bool)
                     (\(i :num).
                      ((((COND :bool->vote->vote->vote)
                         ((((=) :num->num->bool) (i :num))
                          ((((+) :num->num->num) (n :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))) (A :vote))
                       ((f :num->vote) (i :num))))))) (f :num->vote))))))))
           ((((/\) :bool->bool->bool)
             ((((IN) :(num->vote)->((num->vote)->bool)->bool)
               ((g :(num->vote)->num->vote) (y :num->vote)))
              ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
               (\(v :num->vote).
                (((?) :((num->vote)->bool)->bool)
                 (\(f :num->vote).
                  ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                     (v :num->vote))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                        (f :num->vote))
                       ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                         ((((..) :num->num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))
                          ((((+) :num->num->num) (n :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((((INSERT) :vote->(vote->bool)->vote->bool)
                          (A :vote))
                         ((((INSERT) :vote->(vote->bool)->vote->bool)
                           (B :vote)) (EMPTY :vote->bool))))))
                     ((((/\) :bool->bool->bool)
                       ((((=) :vote->vote->bool)
                         ((f :num->vote)
                          ((((+) :num->num->num) (n :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))) (A :vote)))
                      ((P :(num->vote)->bool) (f :num->vote)))))
                   (f :num->vote))))))))
            ((((=) :(num->vote)->(num->vote)->bool)
              ((f :(num->vote)->num->vote)
               ((g :(num->vote)->num->vote) (y :num->vote))))
             (y :num->vote)))))))))))) [43]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "\\f i. if i = n + 1 then @x:vote. T else f i")),42;
  (CARD:((num->vote)->bool)->num)
  {(f:num->vote) | (f:num->vote) IN
                   1..(n:num) + 1 --> {(A:vote), (B:vote)} /\
                   (f:num->vote) ((n:num) + 1) = (A:vote) /\
                   (P:(num->vote)->bool) (f:num->vote)} =
  (CARD:((num->vote)->bool)->num)
  {(f:num->vote) | (f:num->vote) IN 1..(n:num) --> {(A:vote), (B:vote)} /\
                   (P:(num->vote)->bool)
                   (\(i:num).
                        if (i:num) = (n:num) + 1
                        then (A:vote)
                        else (f:num->vote) (i:num))} [44]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC BIJECTIONS_CARD_EQ),43;
  !(x:num->vote) (x':num).
      ~((x':num) IN 1..(n:num))
      ==> (P:(num->vote)->bool) (x:num->vote)
      ==> (x:num->vote) ((n:num) + 1) = (B:vote)
      ==> (!(x':num).
               ~((x':num) = (n:num) + 1 \/ (x':num) IN 1..(n:num))
               ==> (x:num->vote) (x':num) = (@(y:vote). (T:bool)))
      ==> (if (x':num) = (n:num) + 1
           then @(x:vote). (T:bool)
           else (x:num->vote) (x':num)) =
          (@(y:vote). (T:bool)) [45]
  proof
    let x be num->vote;
    let x' be num;
    assume ~((x':num) IN 1..(n:num)) [46];
    assume (P:(num->vote)->bool) (x:num->vote) [47];
    assume (x:num->vote) ((n:num) + 1) = (B:vote) [48];
    assume !(x':num).
               ~((x':num) = (n:num) + 1 \/ (x':num) IN 1..(n:num))
               ==> (x:num->vote) (x':num) = (@(y:vote). (T:bool)) [49];
    (if (x':num) = (n:num) + 1
     then @(x:vote). (T:bool)
     else (x:num->vote) (x':num)) =
    (@(y:vote). (T:bool)) [50]
      by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [ADD1_NOT_IN_NUMSEG]),49,48,47,46;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (TRY
  (FIRST_X_ASSUM
     ((o) MATCH_MP_TAC
        (MATCH_MP (MESON [] (parse_term "P x ==> x = y ==> P y")))))),49,48,47,46,50;
  !(x:num->vote).
      (P:(num->vote)->bool) (x:num->vote)
      ==> (x:num->vote) ((n:num) + 1) = (B:vote)
      ==> (!(x':num).
               ~((x':num) = (n:num) + 1 \/ (x':num) IN 1..(n:num))
               ==> (x:num->vote) (x':num) = (@(y:vote). (T:bool)))
      ==> (P:(num->vote)->bool)
          (\(i:num).
               if (i:num) = (n:num) + 1
               then (B:vote)
               else if (i:num) = (n:num) + 1
                    then @(x:vote). (T:bool)
                    else (x:num->vote) (i:num)) [51]
  proof
    let x be num->vote;
    assume (P:(num->vote)->bool) (x:num->vote) [52];
    assume (x:num->vote) ((n:num) + 1) = (B:vote) [53];
    assume !(x':num).
               ~((x':num) = (n:num) + 1 \/ (x':num) IN 1..(n:num))
               ==> (x:num->vote) (x':num) = (@(y:vote). (T:bool)) [54];
    !(x':num).
        (x:num->vote) (x':num) =
        (\(i:num).
             if (i:num) = (n:num) + 1
             then (B:vote)
             else if (i:num) = (n:num) + 1
                  then @(x:vote). (T:bool)
                  else (x:num->vote) (i:num))
        (x':num) [55]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [ADD1_NOT_IN_NUMSEG])),54,53;
    (x:num->vote) =
    (\(i:num).
         if (i:num) = (n:num) + 1
         then (B:vote)
         else if (i:num) = (n:num) + 1
              then @(x:vote). (T:bool)
              else (x:num->vote) (i:num)) [56]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (TRY (GEN_REWRITE_TAC I [FUN_EQ_THM])),54,53,55;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRY
  (FIRST_X_ASSUM
     ((o) MATCH_MP_TAC
        (MATCH_MP (MESON [] (parse_term "P x ==> x = y ==> P y")))))),54,53,52,56;
  !(x:num->vote).
      (P:(num->vote)->bool) (x:num->vote)
      ==> (x:num->vote) ((n:num) + 1) = (B:vote)
      ==> (!(x':num).
               ~((x':num) = (n:num) + 1 \/ (x':num) IN 1..(n:num))
               ==> (x:num->vote) (x':num) = (@(y:vote). (T:bool)))
      ==> (\(i:num).
               if (i:num) = (n:num) + 1
               then (B:vote)
               else if (i:num) = (n:num) + 1
                    then @(x:vote). (T:bool)
                    else (x:num->vote) (i:num)) =
          (x:num->vote) [57]
  proof
    let x be num->vote;
    assume (P:(num->vote)->bool) (x:num->vote) [58];
    assume (x:num->vote) ((n:num) + 1) = (B:vote) [59];
    assume !(x':num).
               ~((x':num) = (n:num) + 1 \/ (x':num) IN 1..(n:num))
               ==> (x:num->vote) (x':num) = (@(y:vote). (T:bool)) [60];
    !(x':num).
        (\(i:num).
             if (i:num) = (n:num) + 1
             then (B:vote)
             else if (i:num) = (n:num) + 1
                  then @(x:vote). (T:bool)
                  else (x:num->vote) (i:num))
        (x':num) =
        (x:num->vote) (x':num) [61]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [ADD1_NOT_IN_NUMSEG])),60,59,58;
    (\(i:num).
         if (i:num) = (n:num) + 1
         then (B:vote)
         else if (i:num) = (n:num) + 1
              then @(x:vote). (T:bool)
              else (x:num->vote) (i:num)) =
    (x:num->vote) [62]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRY (GEN_REWRITE_TAC I [FUN_EQ_THM])),60,59,58,61;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRY
  (FIRST_X_ASSUM
     ((o) MATCH_MP_TAC
        (MATCH_MP (MESON [] (parse_term "P x ==> x = y ==> P y")))))),60,59,58,62;
  !(y:num->vote) (x:num).
      ~((x:num) = (n:num) + 1 \/ (x:num) IN 1..(n:num))
      ==> (P:(num->vote)->bool)
          (\(i:num).
               if (i:num) = (n:num) + 1
               then (B:vote)
               else (y:num->vote) (i:num))
      ==> (!(x:num).
               ~((x:num) IN 1..(n:num))
               ==> (y:num->vote) (x:num) = (@(y:vote). (T:bool)))
      ==> (if (x:num) = (n:num) + 1
           then (B:vote)
           else (y:num->vote) (x:num)) =
          (@(y:vote). (T:bool)) [63]
  proof
    let y be num->vote;
    let x be num;
    assume ~((x:num) = (n:num) + 1 \/ (x:num) IN 1..(n:num)) [64];
    assume (P:(num->vote)->bool)
           (\(i:num).
                if (i:num) = (n:num) + 1
                then (B:vote)
                else (y:num->vote) (i:num)) [65];
    assume !(x:num).
               ~((x:num) IN 1..(n:num))
               ==> (y:num->vote) (x:num) = (@(y:vote). (T:bool)) [66];
    (if (x:num) = (n:num) + 1 then (B:vote) else (y:num->vote) (x:num)) =
    (@(y:vote). (T:bool)) [67]
      by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [ADD1_NOT_IN_NUMSEG]),66,65,64;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (TRY
  (FIRST_X_ASSUM
     ((o) MATCH_MP_TAC
        (MATCH_MP (MESON [] (parse_term "P x ==> x = y ==> P y")))))),66,65,64,67;
  !(y:num->vote).
      (P:(num->vote)->bool)
      (\(i:num).
           if (i:num) = (n:num) + 1
           then (B:vote)
           else (y:num->vote) (i:num))
      ==> (!(x:num).
               ~((x:num) IN 1..(n:num))
               ==> (y:num->vote) (x:num) = (@(y:vote). (T:bool)))
      ==> (P:(num->vote)->bool)
          (\(i:num).
               if (i:num) = (n:num) + 1
               then (B:vote)
               else (y:num->vote) (i:num)) [68]
  proof
    let y be num->vote;
    assume (P:(num->vote)->bool)
           (\(i:num).
                if (i:num) = (n:num) + 1
                then (B:vote)
                else (y:num->vote) (i:num)) [69];
    assume !(x:num).
               ~((x:num) IN 1..(n:num))
               ==> (y:num->vote) (x:num) = (@(y:vote). (T:bool)) [70];
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (TRY
  (FIRST_X_ASSUM
     ((o) MATCH_MP_TAC
        (MATCH_MP (MESON [] (parse_term "P x ==> x = y ==> P y")))))),70,69,69;
  !(y:num->vote).
      (P:(num->vote)->bool)
      (\(i:num).
           if (i:num) = (n:num) + 1
           then (B:vote)
           else (y:num->vote) (i:num))
      ==> (!(x:num).
               ~((x:num) IN 1..(n:num))
               ==> (y:num->vote) (x:num) = (@(y:vote). (T:bool)))
      ==> (\(i:num).
               if (i:num) = (n:num) + 1
               then @(x:vote). (T:bool)
               else if (i:num) = (n:num) + 1
                    then (B:vote)
                    else (y:num->vote) (i:num)) =
          (y:num->vote) [71]
  proof
    let y be num->vote;
    assume (P:(num->vote)->bool)
           (\(i:num).
                if (i:num) = (n:num) + 1
                then (B:vote)
                else (y:num->vote) (i:num)) [72];
    assume !(x:num).
               ~((x:num) IN 1..(n:num))
               ==> (y:num->vote) (x:num) = (@(y:vote). (T:bool)) [73];
    !(x:num).
        (\(i:num).
             if (i:num) = (n:num) + 1
             then @(x:vote). (T:bool)
             else if (i:num) = (n:num) + 1
                  then (B:vote)
                  else (y:num->vote) (i:num))
        (x:num) =
        (y:num->vote) (x:num) [74]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""] (ASM_MESON_TAC [ADD1_NOT_IN_NUMSEG])),73,72;
    (\(i:num).
         if (i:num) = (n:num) + 1
         then @(x:vote). (T:bool)
         else if (i:num) = (n:num) + 1
              then (B:vote)
              else (y:num->vote) (i:num)) =
    (y:num->vote) [75]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (TRY (GEN_REWRITE_TAC I [FUN_EQ_THM])),73,72,74;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (TRY
  (FIRST_X_ASSUM
     ((o) MATCH_MP_TAC
        (MATCH_MP (MESON [] (parse_term "P x ==> x = y ==> P y")))))),73,72,75;
  (!(x:num->vote).
       (!(x':num).
            ~((x':num) = (n:num) + 1 \/ (x':num) IN 1..(n:num))
            ==> (x:num->vote) (x':num) = (@(y:vote). (T:bool))) /\
       (x:num->vote) ((n:num) + 1) = (B:vote) /\
       (P:(num->vote)->bool) (x:num->vote)
       ==> ((!(x':num).
                 ~((x':num) IN 1..(n:num))
                 ==> (if (x':num) = (n:num) + 1
                      then @(x:vote). (T:bool)
                      else (x:num->vote) (x':num)) =
                     (@(y:vote). (T:bool))) /\
            (P:(num->vote)->bool)
            (\(i:num).
                 if (i:num) = (n:num) + 1
                 then (B:vote)
                 else if (i:num) = (n:num) + 1
                      then @(x:vote). (T:bool)
                      else (x:num->vote) (i:num))) /\
           (\(i:num).
                if (i:num) = (n:num) + 1
                then (B:vote)
                else if (i:num) = (n:num) + 1
                     then @(x:vote). (T:bool)
                     else (x:num->vote) (i:num)) =
           (x:num->vote)) /\
  (!(y:num->vote).
       (!(x:num).
            ~((x:num) IN 1..(n:num))
            ==> (y:num->vote) (x:num) = (@(y:vote). (T:bool))) /\
       (P:(num->vote)->bool)
       (\(i:num).
            if (i:num) = (n:num) + 1
            then (B:vote)
            else (y:num->vote) (i:num))
       ==> ((!(x:num).
                 ~((x:num) = (n:num) + 1 \/ (x:num) IN 1..(n:num))
                 ==> (if (x:num) = (n:num) + 1
                      then (B:vote)
                      else (y:num->vote) (x:num)) =
                     (@(y:vote). (T:bool))) /\
            (P:(num->vote)->bool)
            (\(i:num).
                 if (i:num) = (n:num) + 1
                 then (B:vote)
                 else (y:num->vote) (i:num))) /\
           (\(i:num).
                if (i:num) = (n:num) + 1
                then @(x:vote). (T:bool)
                else if (i:num) = (n:num) + 1
                     then (B:vote)
                     else (y:num->vote) (i:num)) =
           (y:num->vote)) [76]
    by MIZ3_HOL_BRANCHES [] 6 (REPEAT STRIP_TAC),45,51,57,63,68,71;
  (!(x:num->vote).
       (!(x':num).
            ~((x':num) IN 1..(n:num) + 1)
            ==> (x:num->vote) (x':num) = (@(y:vote). (T:bool))) /\
       (x:num->vote) ((n:num) + 1) = (B:vote) /\
       (P:(num->vote)->bool) (x:num->vote)
       ==> ((!(x':num).
                 ~((x':num) IN 1..(n:num))
                 ==> (if (x':num) = (n:num) + 1
                      then @(x:vote). (T:bool)
                      else (x:num->vote) (x':num)) =
                     (@(y:vote). (T:bool))) /\
            (P:(num->vote)->bool)
            (\(i:num).
                 if (i:num) = (n:num) + 1
                 then (B:vote)
                 else if (i:num) = (n:num) + 1
                      then @(x:vote). (T:bool)
                      else (x:num->vote) (i:num))) /\
           (\(i:num).
                if (i:num) = (n:num) + 1
                then (B:vote)
                else if (i:num) = (n:num) + 1
                     then @(x:vote). (T:bool)
                     else (x:num->vote) (i:num)) =
           (x:num->vote)) /\
  (!(y:num->vote).
       (!(x:num).
            ~((x:num) IN 1..(n:num))
            ==> (y:num->vote) (x:num) = (@(y:vote). (T:bool))) /\
       (P:(num->vote)->bool)
       (\(i:num).
            if (i:num) = (n:num) + 1
            then (B:vote)
            else (y:num->vote) (i:num))
       ==> ((!(x:num).
                 ~((x:num) IN 1..(n:num) + 1)
                 ==> (if (x:num) = (n:num) + 1
                      then (B:vote)
                      else (y:num->vote) (x:num)) =
                     (@(y:vote). (T:bool))) /\
            (P:(num->vote)->bool)
            (\(i:num).
                 if (i:num) = (n:num) + 1
                 then (B:vote)
                 else (y:num->vote) (i:num))) /\
           (\(i:num).
                if (i:num) = (n:num) + 1
                then @(x:vote). (T:bool)
                else if (i:num) = (n:num) + 1
                     then (B:vote)
                     else (y:num->vote) (i:num)) =
           (y:num->vote)) [77]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NUMSEG_1_CLAUSES; IN_INSERT]),76;
  ((((/\) :bool->bool->bool)
    (((!) :((num->vote)->bool)->bool)
     (\(x :num->vote).
      ((((==>) :bool->bool->bool)
        ((((IN) :(num->vote)->((num->vote)->bool)->bool)
          (x :num->vote))
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :vote->vote->bool)
                    ((f :num->vote)
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))))) (B :vote)))
                 ((P :(num->vote)->bool) (f :num->vote)))))
              (f :num->vote))))))))
       ((((/\) :bool->bool->bool)
         ((((IN) :(num->vote)->((num->vote)->bool)->bool)
           (\(i :num).
            ((((COND :bool->vote->vote->vote)
               ((((=) :num->num->bool) (i :num))
                ((((+) :num->num->num) (n :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              (((@) :(vote->bool)->vote) (\(x :vote). (T :bool))))
             ((x :num->vote) (i :num)))))
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((P :(num->vote)->bool)
                  (\(i :num).
                   ((((COND :bool->vote->vote->vote)
                      ((((=) :num->num->bool) (i :num))
                       ((((+) :num->num->num) (n :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))) (B :vote))
                    ((f :num->vote) (i :num))))))) (f :num->vote))))))))
        ((((=) :(num->vote)->(num->vote)->bool)
          (\(i :num).
           ((((COND :bool->vote->vote->vote)
              ((((=) :num->num->bool) (i :num))
               ((((+) :num->num->num) (n :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             (B :vote))
            ((((COND :bool->vote->vote->vote)
               ((((=) :num->num->bool) (i :num))
                ((((+) :num->num->num) (n :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
              (((@) :(vote->bool)->vote) (\(x :vote). (T :bool))))
             ((x :num->vote) (i :num)))))) (x :num->vote)))))))
   (((!) :((num->vote)->bool)->bool)
    (\(y :num->vote).
     ((((==>) :bool->bool->bool)
       ((((IN) :(num->vote)->((num->vote)->bool)->bool) (y :num->vote))
        ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
         (\(v :num->vote).
          (((?) :((num->vote)->bool)->bool)
           (\(f :num->vote).
            ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
               (v :num->vote))
              ((((/\) :bool->bool->bool)
                ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                  (f :num->vote))
                 ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (n :num)))
                  ((((INSERT) :vote->(vote->bool)->vote->bool)
                    (A :vote))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (B :vote)) (EMPTY :vote->bool))))))
               ((P :(num->vote)->bool)
                (\(i :num).
                 ((((COND :bool->vote->vote->vote)
                    ((((=) :num->num->bool) (i :num))
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))))) (B :vote))
                  ((f :num->vote) (i :num))))))) (f :num->vote))))))))
      ((((/\) :bool->bool->bool)
        ((((IN) :(num->vote)->((num->vote)->bool)->bool)
          (\(i :num).
           ((((COND :bool->vote->vote->vote)
              ((((=) :num->num->bool) (i :num))
               ((((+) :num->num->num) (n :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             (B :vote)) ((y :num->vote) (i :num)))))
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :vote->vote->bool)
                    ((f :num->vote)
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))))) (B :vote)))
                 ((P :(num->vote)->bool) (f :num->vote)))))
              (f :num->vote))))))))
       ((((=) :(num->vote)->(num->vote)->bool)
         (\(i :num).
          ((((COND :bool->vote->vote->vote)
             ((((=) :num->num->bool) (i :num))
              ((((+) :num->num->num) (n :num))
               ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
            (((@) :(vote->bool)->vote) (\(x :vote). (T :bool))))
           ((((COND :bool->vote->vote->vote)
              ((((=) :num->num->bool) (i :num))
               ((((+) :num->num->num) (n :num))
                ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
             (B :vote)) ((y :num->vote) (i :num)))))) (y :num->vote))))))) [78]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_ELIM_THM; funspace; GSYM UNIV_VOTE; IN_UNIV]),77;
  ((((/\) :bool->bool->bool)
    ((((\/) :bool->bool->bool)
      ((FINITE :((num->vote)->bool)->bool)
       ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
        (\(v :num->vote).
         (((?) :((num->vote)->bool)->bool)
          (\(f :num->vote).
           ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
              (v :num->vote))
             ((((/\) :bool->bool->bool)
               ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                 (f :num->vote))
                ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   ((((+) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((INSERT) :vote->(vote->bool)->vote->bool)
                   (A :vote))
                  ((((INSERT) :vote->(vote->bool)->vote->bool)
                    (B :vote)) (EMPTY :vote->bool))))))
              ((((/\) :bool->bool->bool)
                ((((=) :vote->vote->bool)
                  ((f :num->vote)
                   ((((+) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (B :vote))) ((P :(num->vote)->bool) (f :num->vote)))))
            (f :num->vote))))))))
     ((FINITE :((num->vote)->bool)->bool)
      ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
       (\(v :num->vote).
        (((?) :((num->vote)->bool)->bool)
         (\(f :num->vote).
          ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
             (v :num->vote))
            ((((/\) :bool->bool->bool)
              ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                (f :num->vote))
               ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                 ((((..) :num->num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (n :num)))
                ((((INSERT) :vote->(vote->bool)->vote->bool) (A :vote))
                 ((((INSERT) :vote->(vote->bool)->vote->bool)
                   (B :vote)) (EMPTY :vote->bool))))))
             ((P :(num->vote)->bool)
              (\(i :num).
               ((((COND :bool->vote->vote->vote)
                  ((((=) :num->num->bool) (i :num))
                   ((((+) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (B :vote)) ((f :num->vote) (i :num)))))))
           (f :num->vote)))))))))
   ((((/\) :bool->bool->bool)
     (((!) :((num->vote)->bool)->bool)
      (\(x :num->vote).
       ((((==>) :bool->bool->bool)
         ((((IN) :(num->vote)->((num->vote)->bool)->bool)
           (x :num->vote))
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))
                      ((((+) :num->num->num) (n :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :vote->vote->bool)
                     ((f :num->vote)
                      ((((+) :num->num->num) (n :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))))) (B :vote)))
                  ((P :(num->vote)->bool) (f :num->vote)))))
               (f :num->vote))))))))
        ((((/\) :bool->bool->bool)
          ((((IN) :(num->vote)->((num->vote)->bool)->bool)
            ((\(f :num->vote).
              (\(i :num).
               ((((COND :bool->vote->vote->vote)
                  ((((=) :num->num->bool) (i :num))
                   ((((+) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((@) :(vote->bool)->vote) (\(x :vote). (T :bool))))
                ((f :num->vote) (i :num))))) (x :num->vote)))
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num)))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((P :(num->vote)->bool)
                   (\(i :num).
                    ((((COND :bool->vote->vote->vote)
                       ((((=) :num->num->bool) (i :num))
                        ((((+) :num->num->num) (n :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))) (B :vote))
                     ((f :num->vote) (i :num))))))) (f :num->vote))))))))
         ((((=) :(num->vote)->(num->vote)->bool)
           ((\(f :num->vote).
             (\(i :num).
              ((((COND :bool->vote->vote->vote)
                 ((((=) :num->num->bool) (i :num))
                  ((((+) :num->num->num) (n :num))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                (B :vote)) ((f :num->vote) (i :num)))))
            ((\(f :num->vote).
              (\(i :num).
               ((((COND :bool->vote->vote->vote)
                  ((((=) :num->num->bool) (i :num))
                   ((((+) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((@) :(vote->bool)->vote) (\(x :vote). (T :bool))))
                ((f :num->vote) (i :num))))) (x :num->vote))))
          (x :num->vote)))))))
    (((!) :((num->vote)->bool)->bool)
     (\(y :num->vote).
      ((((==>) :bool->bool->bool)
        ((((IN) :(num->vote)->((num->vote)->bool)->bool)
          (y :num->vote))
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num)))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((P :(num->vote)->bool)
                 (\(i :num).
                  ((((COND :bool->vote->vote->vote)
                     ((((=) :num->num->bool) (i :num))
                      ((((+) :num->num->num) (n :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))))) (B :vote))
                   ((f :num->vote) (i :num))))))) (f :num->vote))))))))
       ((((/\) :bool->bool->bool)
         ((((IN) :(num->vote)->((num->vote)->bool)->bool)
           ((\(f :num->vote).
             (\(i :num).
              ((((COND :bool->vote->vote->vote)
                 ((((=) :num->num->bool) (i :num))
                  ((((+) :num->num->num) (n :num))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                (B :vote)) ((f :num->vote) (i :num))))) (y :num->vote)))
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))
                      ((((+) :num->num->num) (n :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :vote->vote->bool)
                     ((f :num->vote)
                      ((((+) :num->num->num) (n :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))))) (B :vote)))
                  ((P :(num->vote)->bool) (f :num->vote)))))
               (f :num->vote))))))))
        ((((=) :(num->vote)->(num->vote)->bool)
          ((\(f :num->vote).
            (\(i :num).
             ((((COND :bool->vote->vote->vote)
                ((((=) :num->num->bool) (i :num))
                 ((((+) :num->num->num) (n :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               (((@) :(vote->bool)->vote) (\(x :vote). (T :bool))))
              ((f :num->vote) (i :num)))))
           ((\(f :num->vote).
             (\(i :num).
              ((((COND :bool->vote->vote->vote)
                 ((((=) :num->num->bool) (i :num))
                  ((((+) :num->num->num) (n :num))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                (B :vote)) ((f :num->vote) (i :num))))) (y :num->vote))))
         (y :num->vote)))))))) [79]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FINITE_COUNTINGS])),78;
  (((?) :(((num->vote)->num->vote)->bool)->bool)
   (\(g :(num->vote)->num->vote).
    ((((/\) :bool->bool->bool)
      ((((\/) :bool->bool->bool)
        ((FINITE :((num->vote)->bool)->bool)
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :vote->vote->bool)
                    ((f :num->vote)
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))))) (B :vote)))
                 ((P :(num->vote)->bool) (f :num->vote)))))
              (f :num->vote))))))))
       ((FINITE :((num->vote)->bool)->bool)
        ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
         (\(v :num->vote).
          (((?) :((num->vote)->bool)->bool)
           (\(f :num->vote).
            ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
               (v :num->vote))
              ((((/\) :bool->bool->bool)
                ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                  (f :num->vote))
                 ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (n :num)))
                  ((((INSERT) :vote->(vote->bool)->vote->bool)
                    (A :vote))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (B :vote)) (EMPTY :vote->bool))))))
               ((P :(num->vote)->bool)
                (\(i :num).
                 ((((COND :bool->vote->vote->vote)
                    ((((=) :num->num->bool) (i :num))
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))))) (B :vote))
                  ((f :num->vote) (i :num))))))) (f :num->vote)))))))))
     ((((/\) :bool->bool->bool)
       (((!) :((num->vote)->bool)->bool)
        (\(x :num->vote).
         ((((==>) :bool->bool->bool)
           ((((IN) :(num->vote)->((num->vote)->bool)->bool)
             (x :num->vote))
            ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
             (\(v :num->vote).
              (((?) :((num->vote)->bool)->bool)
               (\(f :num->vote).
                ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                   (v :num->vote))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                      (f :num->vote))
                     ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))
                        ((((+) :num->num->num) (n :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (A :vote))
                       ((((INSERT) :vote->(vote->bool)->vote->bool)
                         (B :vote)) (EMPTY :vote->bool))))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :vote->vote->bool)
                       ((f :num->vote)
                        ((((+) :num->num->num) (n :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))) (B :vote)))
                    ((P :(num->vote)->bool) (f :num->vote)))))
                 (f :num->vote))))))))
          ((((/\) :bool->bool->bool)
            ((((IN) :(num->vote)->((num->vote)->bool)->bool)
              ((\(f :num->vote).
                (\(i :num).
                 ((((COND :bool->vote->vote->vote)
                    ((((=) :num->num->bool) (i :num))
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   (((@) :(vote->bool)->vote) (\(x :vote). (T :bool))))
                  ((f :num->vote) (i :num))))) (x :num->vote)))
             ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
              (\(v :num->vote).
               (((?) :((num->vote)->bool)->bool)
                (\(f :num->vote).
                 ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                    (v :num->vote))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                       (f :num->vote))
                      ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (n :num)))
                       ((((INSERT) :vote->(vote->bool)->vote->bool)
                         (A :vote))
                        ((((INSERT) :vote->(vote->bool)->vote->bool)
                          (B :vote)) (EMPTY :vote->bool))))))
                    ((P :(num->vote)->bool)
                     (\(i :num).
                      ((((COND :bool->vote->vote->vote)
                         ((((=) :num->num->bool) (i :num))
                          ((((+) :num->num->num) (n :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))) (B :vote))
                       ((f :num->vote) (i :num))))))) (f :num->vote))))))))
           ((((=) :(num->vote)->(num->vote)->bool)
             ((g :(num->vote)->num->vote)
              ((\(f :num->vote).
                (\(i :num).
                 ((((COND :bool->vote->vote->vote)
                    ((((=) :num->num->bool) (i :num))
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   (((@) :(vote->bool)->vote) (\(x :vote). (T :bool))))
                  ((f :num->vote) (i :num))))) (x :num->vote))))
            (x :num->vote)))))))
      (((!) :((num->vote)->bool)->bool)
       (\(y :num->vote).
        ((((==>) :bool->bool->bool)
          ((((IN) :(num->vote)->((num->vote)->bool)->bool)
            (y :num->vote))
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num)))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((P :(num->vote)->bool)
                   (\(i :num).
                    ((((COND :bool->vote->vote->vote)
                       ((((=) :num->num->bool) (i :num))
                        ((((+) :num->num->num) (n :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))) (B :vote))
                     ((f :num->vote) (i :num))))))) (f :num->vote))))))))
         ((((/\) :bool->bool->bool)
           ((((IN) :(num->vote)->((num->vote)->bool)->bool)
             ((g :(num->vote)->num->vote) (y :num->vote)))
            ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
             (\(v :num->vote).
              (((?) :((num->vote)->bool)->bool)
               (\(f :num->vote).
                ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                   (v :num->vote))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                      (f :num->vote))
                     ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))
                        ((((+) :num->num->num) (n :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (A :vote))
                       ((((INSERT) :vote->(vote->bool)->vote->bool)
                         (B :vote)) (EMPTY :vote->bool))))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :vote->vote->bool)
                       ((f :num->vote)
                        ((((+) :num->num->num) (n :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))) (B :vote)))
                    ((P :(num->vote)->bool) (f :num->vote)))))
                 (f :num->vote))))))))
          ((((=) :(num->vote)->(num->vote)->bool)
            ((\(f :num->vote).
              (\(i :num).
               ((((COND :bool->vote->vote->vote)
                  ((((=) :num->num->bool) (i :num))
                   ((((+) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (((@) :(vote->bool)->vote) (\(x :vote). (T :bool))))
                ((f :num->vote) (i :num)))))
             ((g :(num->vote)->num->vote) (y :num->vote))))
           (y :num->vote)))))))))) [80]
    by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "\\f i. if i = n + 1 then B else f i"))),79;
  (((?) :(((num->vote)->num->vote)->bool)->bool)
   (\(f :(num->vote)->num->vote).
    (((?) :(((num->vote)->num->vote)->bool)->bool)
     (\(g :(num->vote)->num->vote).
      ((((/\) :bool->bool->bool)
        ((((\/) :bool->bool->bool)
          ((FINITE :((num->vote)->bool)->bool)
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))
                       ((((+) :num->num->num) (n :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :vote->vote->bool)
                      ((f :num->vote)
                       ((((+) :num->num->num) (n :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))) (B :vote)))
                   ((P :(num->vote)->bool) (f :num->vote)))))
                (f :num->vote))))))))
         ((FINITE :((num->vote)->bool)->bool)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((P :(num->vote)->bool)
                  (\(i :num).
                   ((((COND :bool->vote->vote->vote)
                      ((((=) :num->num->bool) (i :num))
                       ((((+) :num->num->num) (n :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))) (B :vote))
                    ((f :num->vote) (i :num))))))) (f :num->vote)))))))))
       ((((/\) :bool->bool->bool)
         (((!) :((num->vote)->bool)->bool)
          (\(x :num->vote).
           ((((==>) :bool->bool->bool)
             ((((IN) :(num->vote)->((num->vote)->bool)->bool)
               (x :num->vote))
              ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
               (\(v :num->vote).
                (((?) :((num->vote)->bool)->bool)
                 (\(f :num->vote).
                  ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                     (v :num->vote))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                        (f :num->vote))
                       ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                         ((((..) :num->num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))
                          ((((+) :num->num->num) (n :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((((INSERT) :vote->(vote->bool)->vote->bool)
                          (A :vote))
                         ((((INSERT) :vote->(vote->bool)->vote->bool)
                           (B :vote)) (EMPTY :vote->bool))))))
                     ((((/\) :bool->bool->bool)
                       ((((=) :vote->vote->bool)
                         ((f :num->vote)
                          ((((+) :num->num->num) (n :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))) (B :vote)))
                      ((P :(num->vote)->bool) (f :num->vote)))))
                   (f :num->vote))))))))
            ((((/\) :bool->bool->bool)
              ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                ((f :(num->vote)->num->vote) (x :num->vote)))
               ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
                (\(v :num->vote).
                 (((?) :((num->vote)->bool)->bool)
                  (\(f :num->vote).
                   ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                      (v :num->vote))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                         (f :num->vote))
                        ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                          ((((..) :num->num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (n :num)))
                         ((((INSERT) :vote->(vote->bool)->vote->bool)
                           (A :vote))
                          ((((INSERT) :vote->(vote->bool)->vote->bool)
                            (B :vote)) (EMPTY :vote->bool))))))
                      ((P :(num->vote)->bool)
                       (\(i :num).
                        ((((COND :bool->vote->vote->vote)
                           ((((=) :num->num->bool) (i :num))
                            ((((+) :num->num->num) (n :num))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))))
                          (B :vote)) ((f :num->vote) (i :num)))))))
                    (f :num->vote))))))))
             ((((=) :(num->vote)->(num->vote)->bool)
               ((g :(num->vote)->num->vote)
                ((f :(num->vote)->num->vote) (x :num->vote))))
              (x :num->vote)))))))
        (((!) :((num->vote)->bool)->bool)
         (\(y :num->vote).
          ((((==>) :bool->bool->bool)
            ((((IN) :(num->vote)->((num->vote)->bool)->bool)
              (y :num->vote))
             ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
              (\(v :num->vote).
               (((?) :((num->vote)->bool)->bool)
                (\(f :num->vote).
                 ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                    (v :num->vote))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                       (f :num->vote))
                      ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (n :num)))
                       ((((INSERT) :vote->(vote->bool)->vote->bool)
                         (A :vote))
                        ((((INSERT) :vote->(vote->bool)->vote->bool)
                          (B :vote)) (EMPTY :vote->bool))))))
                    ((P :(num->vote)->bool)
                     (\(i :num).
                      ((((COND :bool->vote->vote->vote)
                         ((((=) :num->num->bool) (i :num))
                          ((((+) :num->num->num) (n :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))) (B :vote))
                       ((f :num->vote) (i :num))))))) (f :num->vote))))))))
           ((((/\) :bool->bool->bool)
             ((((IN) :(num->vote)->((num->vote)->bool)->bool)
               ((g :(num->vote)->num->vote) (y :num->vote)))
              ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
               (\(v :num->vote).
                (((?) :((num->vote)->bool)->bool)
                 (\(f :num->vote).
                  ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                     (v :num->vote))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                        (f :num->vote))
                       ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                         ((((..) :num->num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))
                          ((((+) :num->num->num) (n :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        ((((INSERT) :vote->(vote->bool)->vote->bool)
                          (A :vote))
                         ((((INSERT) :vote->(vote->bool)->vote->bool)
                           (B :vote)) (EMPTY :vote->bool))))))
                     ((((/\) :bool->bool->bool)
                       ((((=) :vote->vote->bool)
                         ((f :num->vote)
                          ((((+) :num->num->num) (n :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))) (B :vote)))
                      ((P :(num->vote)->bool) (f :num->vote)))))
                   (f :num->vote))))))))
            ((((=) :(num->vote)->(num->vote)->bool)
              ((f :(num->vote)->num->vote)
               ((g :(num->vote)->num->vote) (y :num->vote))))
             (y :num->vote)))))))))))) [81]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "\\f i. if i = n + 1 then @x:vote. T else f i")),80;
  (CARD:((num->vote)->bool)->num)
  {(f:num->vote) | (f:num->vote) IN
                   1..(n:num) + 1 --> {(A:vote), (B:vote)} /\
                   (f:num->vote) ((n:num) + 1) = (B:vote) /\
                   (P:(num->vote)->bool) (f:num->vote)} =
  (CARD:((num->vote)->bool)->num)
  {(f:num->vote) | (f:num->vote) IN 1..(n:num) --> {(A:vote), (B:vote)} /\
                   (P:(num->vote)->bool)
                   (\(i:num).
                        if (i:num) = (n:num) + 1
                        then (B:vote)
                        else (f:num->vote) (i:num))} [82]
    by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC BIJECTIONS_CARD_EQ),81;
  (CARD:((num->vote)->bool)->num)
  {(f:num->vote) | (f:num->vote) IN
                   1..(n:num) + 1 --> {(A:vote), (B:vote)} /\
                   (f:num->vote) ((n:num) + 1) = (A:vote) /\
                   (P:(num->vote)->bool) (f:num->vote)} +
  (CARD:((num->vote)->bool)->num)
  {(f:num->vote) | (f:num->vote) IN
                   1..(n:num) + 1 --> {(A:vote), (B:vote)} /\
                   (f:num->vote) ((n:num) + 1) = (B:vote) /\
                   (P:(num->vote)->bool) (f:num->vote)} =
  (CARD:((num->vote)->bool)->num)
  {(f:num->vote) | (f:num->vote) IN 1..(n:num) --> {(A:vote), (B:vote)} /\
                   (P:(num->vote)->bool)
                   (\(i:num).
                        if (i:num) = (n:num) + 1
                        then (A:vote)
                        else (f:num->vote) (i:num))} +
  (CARD:((num->vote)->bool)->num)
  {(f:num->vote) | (f:num->vote) IN 1..(n:num) --> {(A:vote), (B:vote)} /\
                   (P:(num->vote)->bool)
                   (\(i:num).
                        if (i:num) = (n:num) + 1
                        then (B:vote)
                        else (f:num->vote) (i:num))} [83]
    by MIZ3_HOL_BRANCHES [] 2 (BINOP_TAC),44,82;
  ((((/\) :bool->bool->bool)
    ((((=) :num->num->bool)
      ((CARD :((num->vote)->bool)->num)
       ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
        (\(v :num->vote).
         (((?) :((num->vote)->bool)->bool)
          (\(f :num->vote).
           ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
              (v :num->vote))
             ((((/\) :bool->bool->bool)
               ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                 (f :num->vote))
                ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   ((((+) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((INSERT) :vote->(vote->bool)->vote->bool)
                   (A :vote))
                  ((((INSERT) :vote->(vote->bool)->vote->bool)
                    (B :vote)) (EMPTY :vote->bool))))))
              ((P :(num->vote)->bool) (f :num->vote)))) (f :num->vote))))))))
     ((((+) :num->num->num)
       ((CARD :((num->vote)->bool)->num)
        ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
         (\(v :num->vote).
          (((?) :((num->vote)->bool)->bool)
           (\(f :num->vote).
            ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
               (v :num->vote))
              ((((/\) :bool->bool->bool)
                ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                  (f :num->vote))
                 ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    ((((+) :num->num->num) (n :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((INSERT) :vote->(vote->bool)->vote->bool)
                    (A :vote))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (B :vote)) (EMPTY :vote->bool))))))
               ((((/\) :bool->bool->bool)
                 ((((=) :vote->vote->bool)
                   ((f :num->vote)
                    ((((+) :num->num->num) (n :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (A :vote))) ((P :(num->vote)->bool) (f :num->vote)))))
             (f :num->vote))))))))
      ((CARD :((num->vote)->bool)->num)
       ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
        (\(v :num->vote).
         (((?) :((num->vote)->bool)->bool)
          (\(f :num->vote).
           ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
              (v :num->vote))
             ((((/\) :bool->bool->bool)
               ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                 (f :num->vote))
                ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   ((((+) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((INSERT) :vote->(vote->bool)->vote->bool)
                   (A :vote))
                  ((((INSERT) :vote->(vote->bool)->vote->bool)
                    (B :vote)) (EMPTY :vote->bool))))))
              ((((/\) :bool->bool->bool)
                ((((=) :vote->vote->bool)
                  ((f :num->vote)
                   ((((+) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (B :vote))) ((P :(num->vote)->bool) (f :num->vote)))))
            (f :num->vote))))))))))
   ((((=) :num->num->bool)
     ((((+) :num->num->num)
       ((CARD :((num->vote)->bool)->num)
        ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
         (\(v :num->vote).
          (((?) :((num->vote)->bool)->bool)
           (\(f :num->vote).
            ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
               (v :num->vote))
              ((((/\) :bool->bool->bool)
                ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                  (f :num->vote))
                 ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    ((((+) :num->num->num) (n :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((INSERT) :vote->(vote->bool)->vote->bool)
                    (A :vote))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (B :vote)) (EMPTY :vote->bool))))))
               ((((/\) :bool->bool->bool)
                 ((((=) :vote->vote->bool)
                   ((f :num->vote)
                    ((((+) :num->num->num) (n :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (A :vote))) ((P :(num->vote)->bool) (f :num->vote)))))
             (f :num->vote))))))))
      ((CARD :((num->vote)->bool)->num)
       ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
        (\(v :num->vote).
         (((?) :((num->vote)->bool)->bool)
          (\(f :num->vote).
           ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
              (v :num->vote))
             ((((/\) :bool->bool->bool)
               ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                 (f :num->vote))
                ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   ((((+) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((INSERT) :vote->(vote->bool)->vote->bool)
                   (A :vote))
                  ((((INSERT) :vote->(vote->bool)->vote->bool)
                    (B :vote)) (EMPTY :vote->bool))))))
              ((((/\) :bool->bool->bool)
                ((((=) :vote->vote->bool)
                  ((f :num->vote)
                   ((((+) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (B :vote))) ((P :(num->vote)->bool) (f :num->vote)))))
            (f :num->vote)))))))))
    ((((+) :num->num->num)
      ((CARD :((num->vote)->bool)->num)
       ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
        (\(v :num->vote).
         (((?) :((num->vote)->bool)->bool)
          (\(f :num->vote).
           ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
              (v :num->vote))
             ((((/\) :bool->bool->bool)
               ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                 (f :num->vote))
                ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (n :num)))
                 ((((INSERT) :vote->(vote->bool)->vote->bool)
                   (A :vote))
                  ((((INSERT) :vote->(vote->bool)->vote->bool)
                    (B :vote)) (EMPTY :vote->bool))))))
              ((P :(num->vote)->bool)
               (\(i :num).
                ((((COND :bool->vote->vote->vote)
                   ((((=) :num->num->bool) (i :num))
                    ((((+) :num->num->num) (n :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (A :vote)) ((f :num->vote) (i :num)))))))
            (f :num->vote))))))))
     ((CARD :((num->vote)->bool)->num)
      ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
       (\(v :num->vote).
        (((?) :((num->vote)->bool)->bool)
         (\(f :num->vote).
          ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
             (v :num->vote))
            ((((/\) :bool->bool->bool)
              ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                (f :num->vote))
               ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                 ((((..) :num->num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (n :num)))
                ((((INSERT) :vote->(vote->bool)->vote->bool) (A :vote))
                 ((((INSERT) :vote->(vote->bool)->vote->bool)
                   (B :vote)) (EMPTY :vote->bool))))))
             ((P :(num->vote)->bool)
              (\(i :num).
               ((((COND :bool->vote->vote->vote)
                  ((((=) :num->num->bool) (i :num))
                   ((((+) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 (B :vote)) ((f :num->vote) (i :num)))))))
           (f :num->vote)))))))))) [84]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),6,83;
  ?(y:num).
      (CARD:((num->vote)->bool)->num)
      {(f:num->vote) | (f:num->vote) IN
                       1..(n:num) + 1 --> {(A:vote), (B:vote)} /\
                       (P:(num->vote)->bool) (f:num->vote)} =
      (y:num) /\
      (y:num) =
      (CARD:((num->vote)->bool)->num)
      {(f:num->vote) | (f:num->vote) IN
                       1..(n:num) --> {(A:vote), (B:vote)} /\
                       (P:(num->vote)->bool)
                       (\(i:num).
                            if (i:num) = (n:num) + 1
                            then (A:vote)
                            else (f:num->vote) (i:num))} +
      (CARD:((num->vote)->bool)->num)
      {(f:num->vote) | (f:num->vote) IN
                       1..(n:num) --> {(A:vote), (B:vote)} /\
                       (P:(num->vote)->bool)
                       (\(i:num).
                            if (i:num) = (n:num) + 1
                            then (B:vote)
                            else (f:num->vote) (i:num))} [85]
    by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC
  (parse_term
     "CARD {f | f IN (1..(n+1) --> {A,B}) /\\ f(n+1) = A /\\ P f} +\n              CARD {f | f IN (1..(n+1) --> {A,B}) /\\ f(n+1) = B /\\ P f}")),84;
qed by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC EQ_TRANS),85;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Recurrence relations.                                                     *)
(* ------------------------------------------------------------------------- *)

let ALL_COUNTINGS_0 = Miz3_inline.prove
 (`!a. all_countings a 0 = 1 /\ all_countings 0 a = 1`,
  ("@binding:100/ballot.ml:203:4:ALL_COUNTINGS_0:0", {miz|!(a:num).
    (all_countings:num->num->num) (a:num) 0 = 1 /\
    (all_countings:num->num->num) 0 (a:num) = 1 [1]
proof
  !(a:num).
      (CARD:((num->vote)->bool)->num)
      {(\(i:num).
            if (i:num) IN 1..(a:num)
            then (A:vote)
            else @(x:vote). (T:bool))} =
      1 /\
      (CARD:((num->vote)->bool)->num)
      {(\(i:num).
            if (i:num) IN 1..(a:num)
            then (B:vote)
            else @(x:vote). (T:bool))} =
      1 [2]
    by SIMP_TAC [CARD_CLAUSES; FINITE_RULES; NOT_IN_EMPTY; ARITH_SUC];
  !(a:num).
      (CARD:((num->vote)->bool)->num)
      {(f:num->vote) | (f:num->vote) IN
                       1..(a:num) --> {(A:vote), (B:vote)} /\
                       (!(i:num).
                            (i:num) IN 1..(a:num)
                            ==> (f:num->vote) (i:num) = (A:vote))} =
      1 /\
      (CARD:((num->vote)->bool)->num)
      {(f:num->vote) | (f:num->vote) IN
                       1..(a:num) --> {(A:vote), (B:vote)} /\
                       (!(i:num).
                            (i:num) IN 1..(a:num)
                            ==> (f:num->vote) (i:num) = (B:vote))} =
      1 [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [FUNSPACE_FIXED; IN_INSERT]),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [all_countings;
  CARD_NUMSEG_RESTRICT_EXTREMA;
  GSYM IN_NUMSEG;
  LET_DEF;
  LET_END_DEF;
  ADD_CLAUSES;
  VOTE_NOT_EQ]),3;
|miz}));;

let VALID_COUNTINGS_0 = Miz3_inline.prove
 (`valid_countings 0 0 = 1 /\
   !a. valid_countings (SUC a) 0 = 1 /\ valid_countings 0 (SUC a) = 0`,
  ("@binding:100/ballot.ml:210:4:VALID_COUNTINGS_0:0", {miz|(valid_countings:num->num->num) 0 0 = 1 /\
(!(a:num).
     (valid_countings:num->num->num) ((SUC:num->num) (a:num)) 0 = 1 /\
     (valid_countings:num->num->num) 0 ((SUC:num->num) (a:num)) = 0) [1]
proof
  (CARD:((num->vote)->bool)->num) {(\(x:num). @(y:vote). (T:bool))} = 1 [2]
    by SIMP_TAC [CARD_CLAUSES; FINITE_RULES; NOT_IN_EMPTY; ARITH];
  (CARD:((num->vote)->bool)->num)
  {(f:num->vote) | (f:num->vote) = (\(x:num). @(y:vote). (T:bool))} =
  1 [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [SET_RULE (parse_term "{x | x = a} = {a}")]),2;
  (CARD:((num->vote)->bool)->num)
  {(f:num->vote) | (f:num->vote) IN {} --> {(A:vote), (B:vote)}} =
  1 [4]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [funspace; IN_ELIM_THM; NOT_IN_EMPTY; GSYM FUN_EQ_THM]),3;
  !(a:num).
      (CARD:((num->vote)->bool)->num)
      (if !(m:num).
              (m:num) IN 1..(SUC:num->num) (a:num)
              ==> (CARD:(num->bool)->num)
                  {(i:num) | (i:num) IN 1..(m:num) /\
                             (if (i:num) IN 1..(SUC:num->num) (a:num)
                              then (A:vote)
                              else @(x:vote). (T:bool)) =
                             (A:vote)} >
                  (CARD:(num->bool)->num)
                  {(i:num) | (i:num) IN 1..(m:num) /\
                             (if (i:num) IN 1..(SUC:num->num) (a:num)
                              then (A:vote)
                              else @(x:vote). (T:bool)) =
                             (B:vote)}
       then {(\(i:num).
                  if (i:num) IN 1..(SUC:num->num) (a:num)
                  then (A:vote)
                  else @(x:vote). (T:bool))}
       else {}) =
      1 /\
      (CARD:((num->vote)->bool)->num)
      (if !(m:num).
              (m:num) IN 1..(SUC:num->num) (a:num)
              ==> (CARD:(num->bool)->num)
                  {(i:num) | (i:num) IN 1..(m:num) /\
                             (if (i:num) IN 1..(SUC:num->num) (a:num)
                              then (B:vote)
                              else @(x:vote). (T:bool)) =
                             (A:vote)} >
                  (CARD:(num->bool)->num)
                  {(i:num) | (i:num) IN 1..(m:num) /\
                             (if (i:num) IN 1..(SUC:num->num) (a:num)
                              then (B:vote)
                              else @(x:vote). (T:bool)) =
                             (B:vote)}
       then {(\(i:num).
                  if (i:num) IN 1..(SUC:num->num) (a:num)
                  then (B:vote)
                  else @(x:vote). (T:bool))}
       else {}) =
      0 [5]
  proof
    let a be num;
    (!(m:num).
         (m:num) IN 1..(SUC:num->num) (a:num)
         ==> (CARD:(num->bool)->num)
             {(i:num) | (i:num) IN 1..(m:num) /\
                        (if (i:num) IN 1..(SUC:num->num) (a:num)
                         then (A:vote)
                         else @(x:vote). (T:bool)) =
                        (A:vote)} >
             (CARD:(num->bool)->num)
             {(i:num) | (i:num) IN 1..(m:num) /\
                        (if (i:num) IN 1..(SUC:num->num) (a:num)
                         then (A:vote)
                         else @(x:vote). (T:bool)) =
                        (B:vote)})
    ==> (CARD:((num->vote)->bool)->num)
        {(\(i:num).
              if (i:num) IN 1..(SUC:num->num) (a:num)
              then (A:vote)
              else @(x:vote). (T:bool))} =
        1 [6]
    proof
      assume !(m:num).
                 (m:num) IN 1..(SUC:num->num) (a:num)
                 ==> (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(m:num) /\
                                (if (i:num) IN
                                    1..(SUC:num->num) (a:num)
                                 then (A:vote)
                                 else @(x:vote). (T:bool)) =
                                (A:vote)} >
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(m:num) /\
                                (if (i:num) IN
                                    1..(SUC:num->num) (a:num)
                                 then (A:vote)
                                 else @(x:vote). (T:bool)) =
                                (B:vote)} [7];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [CARD_CLAUSES; FINITE_RULES; NOT_IN_EMPTY; ARITH]),7;
    ~(!(m:num).
          (m:num) IN 1..(SUC:num->num) (a:num)
          ==> (CARD:(num->bool)->num)
              {(i:num) | (i:num) IN 1..(m:num) /\
                         (if (i:num) IN 1..(SUC:num->num) (a:num)
                          then (A:vote)
                          else @(x:vote). (T:bool)) =
                         (A:vote)} >
              (CARD:(num->bool)->num)
              {(i:num) | (i:num) IN 1..(m:num) /\
                         (if (i:num) IN 1..(SUC:num->num) (a:num)
                          then (A:vote)
                          else @(x:vote). (T:bool)) =
                         (B:vote)})
    ==> (CARD:((num->vote)->bool)->num) {} = 1 [8]
    proof
      assume ~(!(m:num).
                   (m:num) IN 1..(SUC:num->num) (a:num)
                   ==> (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(m:num) /\
                                  (if (i:num) IN
                                      1..(SUC:num->num) (a:num)
                                   then (A:vote)
                                   else @(x:vote). (T:bool)) =
                                  (A:vote)} >
                       (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(m:num) /\
                                  (if (i:num) IN
                                      1..(SUC:num->num) (a:num)
                                   then (A:vote)
                                   else @(x:vote). (T:bool)) =
                                  (B:vote)}) [9];
      !(k:num).
          (k:num) IN 1..(SUC:num->num) (a:num)
          ==> (CARD:(num->bool)->num)
              {(i:num) | (i:num) IN 1..(k:num) /\
                         (if (i:num) IN 1..(SUC:num->num) (a:num)
                          then (A:vote)
                          else @(x:vote). (T:bool)) =
                         (A:vote)} >
              (CARD:(num->bool)->num)
              {(i:num) | (i:num) IN 1..(k:num) /\
                         (if (i:num) IN 1..(SUC:num->num) (a:num)
                          then (A:vote)
                          else @(x:vote). (T:bool)) =
                         (B:vote)} [10]
      proof
        let k be num;
        (k:num) IN 1..(SUC:num->num) (a:num)
        ==> (CARD:(num->bool)->num)
            {(i:num) | (i:num) IN 1..(k:num) /\
                       (if (i:num) IN 1..(SUC:num->num) (a:num)
                        then (A:vote)
                        else @(x:vote). (T:bool)) =
                       (A:vote)} >
            (CARD:(num->bool)->num)
            {(i:num) | (i:num) IN 1..(k:num) /\
                       (if (i:num) IN 1..(SUC:num->num) (a:num)
                        then (A:vote)
                        else @(x:vote). (T:bool)) =
                       (B:vote)} [11]
        proof
          assume (k:num) IN 1..(SUC:num->num) (a:num) [12];
          1 <= (k:num) /\
          (!(i:num).
               (i:num) <= (k:num) ==> (i:num) <= (SUC:num->num) (a:num))
          ==> (!(i:num).
                   1 <= (i:num) /\ (i:num) <= (k:num)
                   ==> ~((if (i:num) IN 1..(SUC:num->num) (a:num)
                          then (A:vote)
                          else @(x:vote). (T:bool)) =
                         (B:vote))) /\
              ~(!(i:num).
                    1 <= (i:num) /\ (i:num) <= (k:num)
                    ==> ~((if (i:num) IN 1..(SUC:num->num) (a:num)
                           then (A:vote)
                           else @(x:vote). (T:bool)) =
                          (A:vote))) [13]
          proof
            assume 1 <= (k:num) /\
                   (!(i:num).
                        (i:num) <= (k:num)
                        ==> (i:num) <= (SUC:num->num) (a:num)) [14];
            1 <= (k:num) /\
            (!(i:num).
                 (i:num) <= (k:num)
                 ==> (i:num) <= (SUC:num->num) (a:num))
            ==> ~(1 <= 1 /\ 1 <= (k:num))
            ==> (F:bool) [15] by ARITH_TAC;
            ~(1 <= 1 /\ 1 <= (k:num)) ==> (F:bool) [16]
              by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),14,15;
            ~(!(i:num). ~(1 <= (i:num) /\ (i:num) <= (k:num))) [17]
              by MIZ3_HOL_BRANCHES [""] 1 (DISCH_THEN ((o) MP_TAC (SPEC (parse_term "1")))),14,16;
          qed
            by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [IN_NUMSEG; vote_DISTINCT]),14,17;
          1 <= (k:num) /\ (k:num) <= (SUC:num->num) (a:num)
          ==> (!(i:num).
                   1 <= (i:num) /\ (i:num) <= (k:num)
                   ==> ~((if (i:num) IN 1..(SUC:num->num) (a:num)
                          then (A:vote)
                          else @(x:vote). (T:bool)) =
                         (B:vote))) /\
              ~(!(i:num).
                    1 <= (i:num) /\ (i:num) <= (k:num)
                    ==> ~((if (i:num) IN 1..(SUC:num->num) (a:num)
                           then (A:vote)
                           else @(x:vote). (T:bool)) =
                          (A:vote))) [18]
            by MIZ3_HOL_BRANCHES [] 1 (DISCH_THEN
  ((o) ASSUME_TAC
     (MATCH_MP
        (ARITH_RULE
           (parse_term
              "1 <= k /\\ k <= a ==> 1 <= k /\\ !i. i <= k ==> i <= a"))))),13;
          (!(i:num).
               1 <= (i:num) /\ (i:num) <= (k:num)
               ==> ~((if (i:num) IN 1..(SUC:num->num) (a:num)
                      then (A:vote)
                      else @(x:vote). (T:bool)) =
                     (B:vote))) /\
          ~(!(i:num).
                1 <= (i:num) /\ (i:num) <= (k:num)
                ==> ~((if (i:num) IN 1..(SUC:num->num) (a:num)
                       then (A:vote)
                       else @(x:vote). (T:bool)) =
                      (A:vote))) [19]
            by MIZ3_HOL_BRANCHES [""] 1 (FIRST_X_ASSUM ((o) MP_TAC (GEN_REWRITE_RULE I [IN_NUMSEG]))),12,18;
          (CARD:(num->bool)->num)
          {(i:num) | (i:num) IN 1..(k:num) /\
                     (if (i:num) IN 1..(SUC:num->num) (a:num)
                      then (A:vote)
                      else @(x:vote). (T:bool)) =
                     (B:vote)} =
          0 /\
          ~((CARD:(num->bool)->num)
            {(i:num) | (i:num) IN 1..(k:num) /\
                       (if (i:num) IN 1..(SUC:num->num) (a:num)
                        then (A:vote)
                        else @(x:vote). (T:bool)) =
                       (A:vote)} =
            0) [20]
            by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [CARD_NUMSEG_RESTRICT_EXTREMA]),12,19;
        qed
          by MIZ3_HOL_BRANCHES [""] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "b = 0 /\\ ~(a = 0) ==> a > b"))),12,20;
      qed by MIZ3_HOL_BRANCHES [] 1 (DISCH_TAC),11;
      !(m:num).
          (m:num) IN 1..(SUC:num->num) (a:num)
          ==> (CARD:(num->bool)->num)
              {(i:num) | (i:num) IN 1..(m:num) /\
                         (if (i:num) IN 1..(SUC:num->num) (a:num)
                          then (A:vote)
                          else @(x:vote). (T:bool)) =
                         (A:vote)} >
              (CARD:(num->bool)->num)
              {(i:num) | (i:num) IN 1..(m:num) /\
                         (if (i:num) IN 1..(SUC:num->num) (a:num)
                          then (A:vote)
                          else @(x:vote). (T:bool)) =
                         (B:vote)} [21]
        by MIZ3_HOL_BRANCHES [] 1 (X_GEN_TAC (parse_term "k:num")),10;
      ~(!(m:num).
            (m:num) IN 1..(SUC:num->num) (a:num)
            ==> (CARD:(num->bool)->num)
                {(i:num) | (i:num) IN 1..(m:num) /\
                           (if (i:num) IN 1..(SUC:num->num) (a:num)
                            then (A:vote)
                            else @(x:vote). (T:bool)) =
                           (A:vote)} >
                (CARD:(num->bool)->num)
                {(i:num) | (i:num) IN 1..(m:num) /\
                           (if (i:num) IN 1..(SUC:num->num) (a:num)
                            then (A:vote)
                            else @(x:vote). (T:bool)) =
                           (B:vote)})
      ==> (F:bool) [22]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_FORALL_THM]),21;
      (F:bool) [23] by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),9,22;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [CARD_CLAUSES; FINITE_RULES; NOT_IN_EMPTY; ARITH]),9,23;
    (CARD:((num->vote)->bool)->num)
    (if !(m:num).
            (m:num) IN 1..(SUC:num->num) (a:num)
            ==> (CARD:(num->bool)->num)
                {(i:num) | (i:num) IN 1..(m:num) /\
                           (if (i:num) IN 1..(SUC:num->num) (a:num)
                            then (A:vote)
                            else @(x:vote). (T:bool)) =
                           (A:vote)} >
                (CARD:(num->bool)->num)
                {(i:num) | (i:num) IN 1..(m:num) /\
                           (if (i:num) IN 1..(SUC:num->num) (a:num)
                            then (A:vote)
                            else @(x:vote). (T:bool)) =
                           (B:vote)}
     then {(\(i:num).
                if (i:num) IN 1..(SUC:num->num) (a:num)
                then (A:vote)
                else @(x:vote). (T:bool))}
     else {}) =
    1 [24] by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),6,8;
    (!(m:num).
         (m:num) IN 1..(SUC:num->num) (a:num)
         ==> (CARD:(num->bool)->num)
             {(i:num) | (i:num) IN 1..(m:num) /\
                        (if (i:num) IN 1..(SUC:num->num) (a:num)
                         then (B:vote)
                         else @(x:vote). (T:bool)) =
                        (A:vote)} >
             (CARD:(num->bool)->num)
             {(i:num) | (i:num) IN 1..(m:num) /\
                        (if (i:num) IN 1..(SUC:num->num) (a:num)
                         then (B:vote)
                         else @(x:vote). (T:bool)) =
                        (B:vote)})
    ==> (CARD:((num->vote)->bool)->num)
        {(\(i:num).
              if (i:num) IN 1..(SUC:num->num) (a:num)
              then (B:vote)
              else @(x:vote). (T:bool))} =
        0 [25]
    proof
      assume !(m:num).
                 (m:num) IN 1..(SUC:num->num) (a:num)
                 ==> (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(m:num) /\
                                (if (i:num) IN
                                    1..(SUC:num->num) (a:num)
                                 then (B:vote)
                                 else @(x:vote). (T:bool)) =
                                (A:vote)} >
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(m:num) /\
                                (if (i:num) IN
                                    1..(SUC:num->num) (a:num)
                                 then (B:vote)
                                 else @(x:vote). (T:bool)) =
                                (B:vote)} [26];
      (CARD:(num->bool)->num)
      {(i:num) | (i:num) = 1 /\ (B:vote) = (A:vote)} =
      0 /\
      ~((CARD:(num->bool)->num) {(i:num) | (i:num) = 1} = 0) [27] by SIMP_TAC
  [vote_DISTINCT;
  SET_RULE (parse_term "{x | F} = {} /\\ {x | x = a} = {a}");
  CARD_CLAUSES;
  FINITE_RULES;
  NOT_IN_EMPTY;
  ARITH];
      (CARD:(num->bool)->num)
      {(i:num) | (i:num) = 1 /\
                 (if 1 <= 1 /\ 1 <= (SUC:num->num) (a:num)
                  then (B:vote)
                  else @(x:vote). (T:bool)) =
                 (A:vote)} =
      0 /\
      ~((CARD:(num->bool)->num)
        {(i:num) | (i:num) = 1 /\
                   (if 1 <= 1 /\ 1 <= (SUC:num->num) (a:num)
                    then (B:vote)
                    else @(x:vote). (T:bool)) =
                   (B:vote)} =
        0) [28]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_NUMSEG; LE_REFL; ARITH_RULE (parse_term "1 <= SUC n")]),27;
      (CARD:(num->bool)->num)
      {(i:num) | (i:num) = 1 /\
                 (if 1 <= (i:num) /\ (i:num) <= (SUC:num->num) (a:num)
                  then (B:vote)
                  else @(x:vote). (T:bool)) =
                 (A:vote)} =
      0 /\
      ~((CARD:(num->bool)->num)
        {(i:num) | (i:num) = 1 /\
                   (if 1 <= (i:num) /\
                       (i:num) <= (SUC:num->num) (a:num)
                    then (B:vote)
                    else @(x:vote). (T:bool)) =
                   (B:vote)} =
        0) [29]
        by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC
  [SET_RULE (parse_term "{x | x = a /\\ P x} = {x | x = a /\\ P a}")]),28;
      ~((CARD:(num->bool)->num)
        {(i:num) | (i:num) = 1 /\
                   (if 1 <= (i:num) /\
                       (i:num) <= (SUC:num->num) (a:num)
                    then (B:vote)
                    else @(x:vote). (T:bool)) =
                   (A:vote)} >
        (CARD:(num->bool)->num)
        {(i:num) | (i:num) = 1 /\
                   (if 1 <= (i:num) /\
                       (i:num) <= (SUC:num->num) (a:num)
                    then (B:vote)
                    else @(x:vote). (T:bool)) =
                   (B:vote)}) [30]
        by MIZ3_HOL_BRANCHES [] 1 (MATCH_MP_TAC (ARITH_RULE (parse_term "b = 0 /\\ ~(a = 0) ==> ~(b > a)"))),29;
      ~(1 IN 1..(SUC:num->num) (a:num)
        ==> (CARD:(num->bool)->num)
            {(i:num) | (i:num) = 1 /\
                       (if (i:num) IN 1..(SUC:num->num) (a:num)
                        then (B:vote)
                        else @(x:vote). (T:bool)) =
                       (A:vote)} >
            (CARD:(num->bool)->num)
            {(i:num) | (i:num) = 1 /\
                       (if (i:num) IN 1..(SUC:num->num) (a:num)
                        then (B:vote)
                        else @(x:vote). (T:bool)) =
                       (B:vote)}) [31]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_NUMSEG; LE_REFL; ARITH_RULE (parse_term "1 <= SUC n")]),30;
      ~(1 IN 1..(SUC:num->num) (a:num)
        ==> (CARD:(num->bool)->num)
            {(i:num) | (i:num) IN 1..1 /\
                       (if (i:num) IN 1..(SUC:num->num) (a:num)
                        then (B:vote)
                        else @(x:vote). (T:bool)) =
                       (A:vote)} >
            (CARD:(num->bool)->num)
            {(i:num) | (i:num) IN 1..1 /\
                       (if (i:num) IN 1..(SUC:num->num) (a:num)
                        then (B:vote)
                        else @(x:vote). (T:bool)) =
                       (B:vote)}) [32]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NUMSEG_SING; IN_SING]),31;
      ?(m:num).
          ~((m:num) IN 1..(SUC:num->num) (a:num)
            ==> (CARD:(num->bool)->num)
                {(i:num) | (i:num) IN 1..(m:num) /\
                           (if (i:num) IN 1..(SUC:num->num) (a:num)
                            then (B:vote)
                            else @(x:vote). (T:bool)) =
                           (A:vote)} >
                (CARD:(num->bool)->num)
                {(i:num) | (i:num) IN 1..(m:num) /\
                           (if (i:num) IN 1..(SUC:num->num) (a:num)
                            then (B:vote)
                            else @(x:vote). (T:bool)) =
                           (B:vote)}) [33]
        by MIZ3_HOL_BRANCHES [] 1 (EXISTS_TAC (parse_term "1")),32;
      (!(m:num).
           (m:num) IN 1..(SUC:num->num) (a:num)
           ==> (CARD:(num->bool)->num)
               {(i:num) | (i:num) IN 1..(m:num) /\
                          (if (i:num) IN 1..(SUC:num->num) (a:num)
                           then (B:vote)
                           else @(x:vote). (T:bool)) =
                          (A:vote)} >
               (CARD:(num->bool)->num)
               {(i:num) | (i:num) IN 1..(m:num) /\
                          (if (i:num) IN 1..(SUC:num->num) (a:num)
                           then (B:vote)
                           else @(x:vote). (T:bool)) =
                          (B:vote)})
      ==> (F:bool) [34]
        by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [NOT_FORALL_THM]),33;
      (F:bool) [35] by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM MP_TAC),26,34;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_SIMP_TAC [CARD_CLAUSES; FINITE_RULES; NOT_IN_EMPTY; ARITH]),26,35;
    ~(!(m:num).
          (m:num) IN 1..(SUC:num->num) (a:num)
          ==> (CARD:(num->bool)->num)
              {(i:num) | (i:num) IN 1..(m:num) /\
                         (if (i:num) IN 1..(SUC:num->num) (a:num)
                          then (B:vote)
                          else @(x:vote). (T:bool)) =
                         (A:vote)} >
              (CARD:(num->bool)->num)
              {(i:num) | (i:num) IN 1..(m:num) /\
                         (if (i:num) IN 1..(SUC:num->num) (a:num)
                          then (B:vote)
                          else @(x:vote). (T:bool)) =
                         (B:vote)})
    ==> (CARD:((num->vote)->bool)->num) {} = 0 [36]
    proof
      assume ~(!(m:num).
                   (m:num) IN 1..(SUC:num->num) (a:num)
                   ==> (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(m:num) /\
                                  (if (i:num) IN
                                      1..(SUC:num->num) (a:num)
                                   then (B:vote)
                                   else @(x:vote). (T:bool)) =
                                  (A:vote)} >
                       (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(m:num) /\
                                  (if (i:num) IN
                                      1..(SUC:num->num) (a:num)
                                   then (B:vote)
                                   else @(x:vote). (T:bool)) =
                                  (B:vote)}) [37];
    qed
      by MIZ3_HOL_CONTEXT [""] (ASM_SIMP_TAC [CARD_CLAUSES; FINITE_RULES; NOT_IN_EMPTY; ARITH]),37;
    (CARD:((num->vote)->bool)->num)
    (if !(m:num).
            (m:num) IN 1..(SUC:num->num) (a:num)
            ==> (CARD:(num->bool)->num)
                {(i:num) | (i:num) IN 1..(m:num) /\
                           (if (i:num) IN 1..(SUC:num->num) (a:num)
                            then (B:vote)
                            else @(x:vote). (T:bool)) =
                           (A:vote)} >
                (CARD:(num->bool)->num)
                {(i:num) | (i:num) IN 1..(m:num) /\
                           (if (i:num) IN 1..(SUC:num->num) (a:num)
                            then (B:vote)
                            else @(x:vote). (T:bool)) =
                           (B:vote)}
     then {(\(i:num).
                if (i:num) IN 1..(SUC:num->num) (a:num)
                then (B:vote)
                else @(x:vote). (T:bool))}
     else {}) =
    0 [38] by MIZ3_HOL_BRANCHES [] 2 (COND_CASES_TAC),25,36;
  qed by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),24,38;
  (((!) :(num->bool)->bool)
   (\(a :num).
    ((((/\) :bool->bool->bool)
      ((((=) :num->num->bool)
        ((CARD :((num->vote)->bool)->num)
         ((((COND :bool->((num->vote)->bool)->((num->vote)->bool)->(num->vote)->bool)
            ((((IN) :(num->vote)->((num->vote)->bool)->bool)
              (\(i :num).
               ((((COND :bool->vote->vote->vote)
                  ((((IN) :num->(num->bool)->bool) (i :num))
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    ((SUC :num->num) (a :num))))) (A :vote))
                (((@) :(vote->bool)->vote) (\(x :vote). (T :bool))))))
             ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
              (\(v :num->vote).
               (((?) :((num->vote)->bool)->bool)
                (\(f :num->vote).
                 ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                    (v :num->vote))
                   (((!) :(num->bool)->bool)
                    (\(m :num).
                     ((((==>) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (m :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))
                         ((SUC :num->num) (a :num)))))
                      ((((>) :num->num->bool)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (A :vote))))
                              (i :num))))))))
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote))))
                             (i :num)))))))))))) (f :num->vote))))))))
           ((((INSERT) :(num->vote)->((num->vote)->bool)->(num->vote)->bool)
             (\(i :num).
              ((((COND :bool->vote->vote->vote)
                 ((((IN) :num->(num->bool)->bool) (i :num))
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   ((SUC :num->num) (a :num))))) (A :vote))
               (((@) :(vote->bool)->vote) (\(x :vote). (T :bool))))))
            (EMPTY :(num->vote)->bool))) (EMPTY :(num->vote)->bool))))
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
     ((((=) :num->num->bool)
       ((CARD :((num->vote)->bool)->num)
        ((((COND :bool->((num->vote)->bool)->((num->vote)->bool)->(num->vote)->bool)
           ((((IN) :(num->vote)->((num->vote)->bool)->bool)
             (\(i :num).
              ((((COND :bool->vote->vote->vote)
                 ((((IN) :num->(num->bool)->bool) (i :num))
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   ((SUC :num->num) (a :num))))) (B :vote))
               (((@) :(vote->bool)->vote) (\(x :vote). (T :bool))))))
            ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
             (\(v :num->vote).
              (((?) :((num->vote)->bool)->bool)
               (\(f :num->vote).
                ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                   (v :num->vote))
                  (((!) :(num->bool)->bool)
                   (\(m :num).
                    ((((==>) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (m :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))
                        ((SUC :num->num) (a :num)))))
                     ((((>) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (A :vote))))
                             (i :num))))))))
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (m :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num)))))))))))) (f :num->vote))))))))
          ((((INSERT) :(num->vote)->((num->vote)->bool)->(num->vote)->bool)
            (\(i :num).
             ((((COND :bool->vote->vote->vote)
                ((((IN) :num->(num->bool)->bool) (i :num))
                 ((((..) :num->num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  ((SUC :num->num) (a :num))))) (B :vote))
              (((@) :(vote->bool)->vote) (\(x :vote). (T :bool))))))
           (EMPTY :(num->vote)->bool))) (EMPTY :(num->vote)->bool))))
      ((NUMERAL :num->num) (_0 :num)))))) [39]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IN_ELIM_THM]),5;
  (((!) :(num->bool)->bool)
   (\(a :num).
    ((((/\) :bool->bool->bool)
      ((((=) :num->num->bool)
        ((CARD :((num->vote)->bool)->num)
         ((((INTER) :((num->vote)->bool)->((num->vote)->bool)->(num->vote)->bool)
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))
                       ((SUC :num->num) (a :num))))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  (((!) :(num->bool)->bool)
                   (\(i :num).
                    ((((==>) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (i :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))
                        ((SUC :num->num) (a :num)))))
                     ((((=) :vote->vote->bool)
                       ((f :num->vote) (i :num))) (A :vote)))))))
                (f :num->vote)))))))
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                (((!) :(num->bool)->bool)
                 (\(m :num).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (m :num))
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))
                      ((SUC :num->num) (a :num)))))
                   ((((>) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (m :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (A :vote))))
                           (i :num))))))))
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (m :num))))
                            ((((=) :vote->vote->bool)
                              ((f :num->vote) (i :num))) (B :vote))))
                          (i :num)))))))))))) (f :num->vote)))))))))
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
     ((((=) :num->num->bool)
       ((CARD :((num->vote)->bool)->num)
        ((((INTER) :((num->vote)->bool)->((num->vote)->bool)->(num->vote)->bool)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))
                      ((SUC :num->num) (a :num))))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 (((!) :(num->bool)->bool)
                  (\(i :num).
                   ((((==>) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (i :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))
                       ((SUC :num->num) (a :num)))))
                    ((((=) :vote->vote->bool)
                      ((f :num->vote) (i :num))) (B :vote)))))))
               (f :num->vote)))))))
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               (((!) :(num->bool)->bool)
                (\(m :num).
                 ((((==>) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (m :num))
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))
                     ((SUC :num->num) (a :num)))))
                  ((((>) :num->num->bool)
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (m :num))))
                            ((((=) :vote->vote->bool)
                              ((f :num->vote) (i :num))) (A :vote))))
                          (i :num))))))))
                   ((CARD :(num->bool)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(i :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (i :num))
                             ((((..) :num->num->num->bool)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              (m :num))))
                           ((((=) :vote->vote->bool)
                             ((f :num->vote) (i :num))) (B :vote))))
                         (i :num)))))))))))) (f :num->vote)))))))))
      ((NUMERAL :num->num) (_0 :num)))))) [40]
    by MIZ3_HOL_BRANCHES [] 1 (exec_tactic "let lemma =\n  prove\n    ((parse_term \"{x} INTER s = if x IN s then {x} else {}\"),\n      (then_ COND_CASES_TAC (ASM SET_TAC []))) in\nREWRITE_TAC [FUNSPACE_FIXED; IN_INSERT; lemma]"),39;
  (((!) :(num->bool)->bool)
   (\(a :num).
    ((((/\) :bool->bool->bool)
      ((((=) :num->num->bool)
        ((CARD :((num->vote)->bool)->num)
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))
                     ((SUC :num->num) (a :num))))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(i :num).
                    ((((==>) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (i :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))
                        ((SUC :num->num) (a :num)))))
                     ((((=) :vote->vote->bool)
                       ((f :num->vote) (i :num))) (A :vote))))))
                 (((!) :(num->bool)->bool)
                  (\(m :num).
                   ((((==>) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (m :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))
                       ((SUC :num->num) (a :num)))))
                    ((((>) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (m :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (A :vote))))
                            (i :num))))))))
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (m :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (B :vote))))
                           (i :num)))))))))))))) (f :num->vote))))))))
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
     ((((=) :num->num->bool)
       ((CARD :((num->vote)->bool)->num)
        ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
         (\(v :num->vote).
          (((?) :((num->vote)->bool)->bool)
           (\(f :num->vote).
            ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
               (v :num->vote))
              ((((/\) :bool->bool->bool)
                ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                  (f :num->vote))
                 ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    ((SUC :num->num) (a :num))))
                  ((((INSERT) :vote->(vote->bool)->vote->bool)
                    (A :vote))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (B :vote)) (EMPTY :vote->bool))))))
               ((((/\) :bool->bool->bool)
                 (((!) :(num->bool)->bool)
                  (\(i :num).
                   ((((==>) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (i :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))
                       ((SUC :num->num) (a :num)))))
                    ((((=) :vote->vote->bool)
                      ((f :num->vote) (i :num))) (B :vote))))))
                (((!) :(num->bool)->bool)
                 (\(m :num).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (m :num))
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))
                      ((SUC :num->num) (a :num)))))
                   ((((>) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (m :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (A :vote))))
                           (i :num))))))))
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (m :num))))
                            ((((=) :vote->vote->bool)
                              ((f :num->vote) (i :num))) (B :vote))))
                          (i :num)))))))))))))) (f :num->vote))))))))
      ((NUMERAL :num->num) (_0 :num)))))) [41]
    by MIZ3_HOL_BRANCHES [] 1 (ONCE_REWRITE_TAC
  [SET_RULE
     (parse_term
        "{x | P x /\\ Q x /\\ R x} =\n                             {x | P x /\\ Q x} INTER {x | R x}")]),40;
  ((((/\) :bool->bool->bool)
    ((((=) :num->num->bool)
      ((CARD :((num->vote)->bool)->num)
       ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
        (\(v :num->vote).
         (((?) :((num->vote)->bool)->bool)
          (\(f :num->vote).
           ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
              (v :num->vote))
             ((((IN) :(num->vote)->((num->vote)->bool)->bool)
               (f :num->vote))
              ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                (EMPTY :num->bool))
               ((((INSERT) :vote->(vote->bool)->vote->bool) (A :vote))
                ((((INSERT) :vote->(vote->bool)->vote->bool) (B :vote))
                 (EMPTY :vote->bool)))))) (f :num->vote))))))))
     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
   (((!) :(num->bool)->bool)
    (\(a :num).
     ((((/\) :bool->bool->bool)
       ((((=) :num->num->bool)
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))
                      ((SUC :num->num) (a :num))))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   (((!) :(num->bool)->bool)
                    (\(i :num).
                     ((((==>) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (i :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))
                         ((SUC :num->num) (a :num)))))
                      ((((=) :vote->vote->bool)
                        ((f :num->vote) (i :num))) (A :vote))))))
                  (((!) :(num->bool)->bool)
                   (\(m :num).
                    ((((==>) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (m :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))
                        ((SUC :num->num) (a :num)))))
                     ((((>) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (A :vote))))
                             (i :num))))))))
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (m :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num)))))))))))))) (f :num->vote))))))))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
      ((((=) :num->num->bool)
        ((CARD :((num->vote)->bool)->num)
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))
                     ((SUC :num->num) (a :num))))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(i :num).
                    ((((==>) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (i :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))
                        ((SUC :num->num) (a :num)))))
                     ((((=) :vote->vote->bool)
                       ((f :num->vote) (i :num))) (B :vote))))))
                 (((!) :(num->bool)->bool)
                  (\(m :num).
                   ((((==>) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (m :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))
                       ((SUC :num->num) (a :num)))))
                    ((((>) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (m :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (A :vote))))
                            (i :num))))))))
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (m :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (B :vote))))
                           (i :num)))))))))))))) (f :num->vote))))))))
       ((NUMERAL :num->num) (_0 :num))))))) [42]
    by MIZ3_HOL_BRANCHES [] 2 (CONJ_TAC),4,41;
  ((((/\) :bool->bool->bool)
    ((((=) :num->num->bool)
      ((CARD :((num->vote)->bool)->num)
       ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
        (\(v :num->vote).
         (((?) :((num->vote)->bool)->bool)
          (\(f :num->vote).
           ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
              (v :num->vote))
             ((((/\) :bool->bool->bool)
               ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                 (f :num->vote))
                ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   ((NUMERAL :num->num) (_0 :num))))
                 ((((INSERT) :vote->(vote->bool)->vote->bool)
                   (A :vote))
                  ((((INSERT) :vote->(vote->bool)->vote->bool)
                    (B :vote)) (EMPTY :vote->bool))))))
              ((((/\) :bool->bool->bool)
                (((!) :(num->bool)->bool)
                 (\(i :num).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (i :num))
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))
                      ((NUMERAL :num->num) (_0 :num)))))
                   ((((=) :vote->vote->bool) ((f :num->vote) (i :num)))
                    (B :vote))))))
               ((((/\) :bool->bool->bool)
                 (((!) :(num->bool)->bool)
                  (\(i :num).
                   ((((==>) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (i :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))
                       ((NUMERAL :num->num) (_0 :num)))))
                    ((((=) :vote->vote->bool)
                      ((f :num->vote) (i :num))) (A :vote))))))
                (((!) :(num->bool)->bool)
                 (\(m :num).
                  ((((==>) :bool->bool->bool)
                    ((((IN) :num->(num->bool)->bool) (m :num))
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))
                      ((NUMERAL :num->num) (_0 :num)))))
                   ((((>) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (m :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (A :vote))))
                           (i :num))))))))
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (m :num))))
                            ((((=) :vote->vote->bool)
                              ((f :num->vote) (i :num))) (B :vote))))
                          (i :num))))))))))))))) (f :num->vote))))))))
     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
   (((!) :(num->bool)->bool)
    (\(a :num).
     ((((/\) :bool->bool->bool)
       ((((=) :num->num->bool)
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))
                      ((SUC :num->num) (a :num))))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   (((!) :(num->bool)->bool)
                    (\(i :num).
                     ((((==>) :bool->bool->bool)
                       ((((IN) :num->(num->bool)->bool) (i :num))
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))
                         ((SUC :num->num) (a :num)))))
                      ((((=) :vote->vote->bool)
                        ((f :num->vote) (i :num))) (A :vote))))))
                  (((!) :(num->bool)->bool)
                   (\(m :num).
                    ((((==>) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (m :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))
                        ((SUC :num->num) (a :num)))))
                     ((((>) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (A :vote))))
                             (i :num))))))))
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (m :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num)))))))))))))) (f :num->vote))))))))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
      ((((=) :num->num->bool)
        ((CARD :((num->vote)->bool)->num)
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))
                     ((SUC :num->num) (a :num))))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  (((!) :(num->bool)->bool)
                   (\(i :num).
                    ((((==>) :bool->bool->bool)
                      ((((IN) :num->(num->bool)->bool) (i :num))
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))
                        ((SUC :num->num) (a :num)))))
                     ((((=) :vote->vote->bool)
                       ((f :num->vote) (i :num))) (B :vote))))))
                 (((!) :(num->bool)->bool)
                  (\(m :num).
                   ((((==>) :bool->bool->bool)
                     ((((IN) :num->(num->bool)->bool) (m :num))
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))
                       ((SUC :num->num) (a :num)))))
                    ((((>) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (m :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (A :vote))))
                            (i :num))))))))
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (m :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (B :vote))))
                           (i :num)))))))))))))) (f :num->vote))))))))
       ((NUMERAL :num->num) (_0 :num))))))) [43]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [CONJUNCT1 NUMSEG_CLAUSES; ARITH_EQ; NOT_IN_EMPTY]),42;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC
  [valid_countings;
  CARD_NUMSEG_RESTRICT_EXTREMA;
  GSYM IN_NUMSEG;
  LET_DEF;
  LET_END_DEF;
  ADD_CLAUSES;
  VOTE_NOT_EQ;
  TAUT (parse_term "a /\\ a /\\ b <=> a /\\ b")]),43;
|miz}));;

let ALL_COUNTINGS_SUC = Miz3_inline.prove
 (`!a b. all_countings (a + 1) (b + 1) =
                all_countings a (b + 1) + all_countings (a + 1) b`,
  ("@binding:100/ballot.ml:248:4:ALL_COUNTINGS_SUC:0", {miz|!(a:num) (b:num).
    (all_countings:num->num->num) ((a:num) + 1) ((b:num) + 1) =
    (all_countings:num->num->num) (a:num) ((b:num) + 1) +
    (all_countings:num->num->num) ((a:num) + 1) (b:num) [1]
proof
  let a b be num;
  (((!) :(num->bool)->bool)
   (\(n :num).
    ((((==>) :bool->bool->bool)
      ((((=) :num->num->bool)
        ((((+) :num->num->num) (a :num))
         ((((+) :num->num->num) (b :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       (n :num)))
     ((((=) :num->num->bool)
       (((LET :(num->num)->num->num)
         (\(n :num).
          ((LET_END :num->num)
           ((CARD :((num->vote)->bool)->num)
            ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
             (\(v :num->vote).
              (((?) :((num->vote)->bool)->bool)
               (\(f :num->vote).
                ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                   (v :num->vote))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                      (f :num->vote))
                     ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (n :num)))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (A :vote))
                       ((((INSERT) :vote->(vote->bool)->vote->bool)
                         (B :vote)) (EMPTY :vote->bool))))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (A :vote))))
                             (i :num))))))))
                      ((((+) :num->num->num) (a :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num))))))))
                     ((((+) :num->num->num) (b :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))))
                 (f :num->vote))))))))))
        ((((+) :num->num->num) (n :num))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
      ((((+) :num->num->num)
        (((LET :(num->num)->num->num)
          (\(n :num).
           ((LET_END :num->num)
            ((CARD :((num->vote)->bool)->num)
             ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
              (\(v :num->vote).
               (((?) :((num->vote)->bool)->bool)
                (\(f :num->vote).
                 ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                    (v :num->vote))
                   ((((/\) :bool->bool->bool)
                     ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                       (f :num->vote))
                      ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                        ((((..) :num->num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (n :num)))
                       ((((INSERT) :vote->(vote->bool)->vote->bool)
                         (A :vote))
                        ((((INSERT) :vote->(vote->bool)->vote->bool)
                          (B :vote)) (EMPTY :vote->bool))))))
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (n :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (A :vote))))
                              (i :num)))))))) (a :num)))
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote))))
                             (i :num))))))))
                      ((((+) :num->num->num) (b :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))))
                  (f :num->vote)))))))))) (n :num)))
       (((LET :(num->num)->num->num)
         (\(n :num).
          ((LET_END :num->num)
           ((CARD :((num->vote)->bool)->num)
            ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
             (\(v :num->vote).
              (((?) :((num->vote)->bool)->bool)
               (\(f :num->vote).
                ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                   (v :num->vote))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                      (f :num->vote))
                     ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (n :num)))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (A :vote))
                       ((((INSERT) :vote->(vote->bool)->vote->bool)
                         (B :vote)) (EMPTY :vote->bool))))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (A :vote))))
                             (i :num))))))))
                      ((((+) :num->num->num) (a :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num)))))))) (b :num)))))
                 (f :num->vote)))))))))) (n :num))))))) [2]
  proof
    let n be num;
    assume (a:num) + (b:num) + 1 = (n:num) [3];
    (CARD:((num->vote)->bool)->num)
    {(f:num->vote) | (f:num->vote) IN
                     1..(n:num) --> {(A:vote), (B:vote)} /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) /\
                                (if (i:num) = (n:num) + 1
                                 then (T:bool)
                                 else (f:num->vote) (i:num) = (A:vote))} +
                     1 =
                     (a:num) + 1 /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) /\
                                (if (i:num) = (n:num) + 1
                                 then (F:bool)
                                 else (f:num->vote) (i:num) = (B:vote))} =
                     (b:num) + 1} =
    (CARD:((num->vote)->bool)->num)
    {(f:num->vote) | (f:num->vote) IN
                     1..(n:num) --> {(A:vote), (B:vote)} /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) /\
                                (f:num->vote) (i:num) = (A:vote)} =
                     (a:num) /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) /\
                                (f:num->vote) (i:num) = (B:vote)} =
                     (b:num) + 1} [4]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [IN_NUMSEG_RESTRICT_FALSE; LE_REFL; EQ_ADD_RCANCEL]),3;
    (CARD:((num->vote)->bool)->num)
    {(f:num->vote) | (f:num->vote) IN
                     1..(n:num) --> {(A:vote), (B:vote)} /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                (if (i:num) = (n:num) + 1
                                 then (T:bool)
                                 else (f:num->vote) (i:num) = (A:vote))} =
                     (a:num) + 1 /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                (if (i:num) = (n:num) + 1
                                 then (F:bool)
                                 else (f:num->vote) (i:num) = (B:vote))} =
                     (b:num) + 1} =
    (CARD:((num->vote)->bool)->num)
    {(f:num->vote) | (f:num->vote) IN
                     1..(n:num) --> {(A:vote), (B:vote)} /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) /\
                                (f:num->vote) (i:num) = (A:vote)} =
                     (a:num) /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) /\
                                (f:num->vote) (i:num) = (B:vote)} =
                     (b:num) + 1} [5]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CARD_NUMSEG_RESTRICT_SUC]),3,4;
    (CARD:((num->vote)->bool)->num)
    {(f:num->vote) | (f:num->vote) IN
                     1..(n:num) --> {(A:vote), (B:vote)} /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                (if (i:num) = (n:num) + 1
                                 then (A:vote) = (A:vote)
                                 else (f:num->vote) (i:num) = (A:vote))} =
                     (a:num) + 1 /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                (if (i:num) = (n:num) + 1
                                 then (A:vote) = (B:vote)
                                 else (f:num->vote) (i:num) = (B:vote))} =
                     (b:num) + 1} =
    (CARD:((num->vote)->bool)->num)
    {(f:num->vote) | (f:num->vote) IN
                     1..(n:num) --> {(A:vote), (B:vote)} /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) /\
                                (f:num->vote) (i:num) = (A:vote)} =
                     (a:num) /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) /\
                                (f:num->vote) (i:num) = (B:vote)} =
                     (b:num) + 1} [6]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [vote_DISTINCT]),3,5;
    (CARD:((num->vote)->bool)->num)
    {(f:num->vote) | (f:num->vote) IN
                     1..(n:num) --> {(A:vote), (B:vote)} /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                (if (i:num) = (n:num) + 1
                                 then ((=):vote->vote->bool) (A:vote)
                                 else ((=):vote->vote->bool)
                                      ((f:num->vote) (i:num)))
                                (A:vote)} =
                     (a:num) + 1 /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                (if (i:num) = (n:num) + 1
                                 then ((=):vote->vote->bool) (A:vote)
                                 else ((=):vote->vote->bool)
                                      ((f:num->vote) (i:num)))
                                (B:vote)} =
                     (b:num) + 1} =
    (CARD:((num->vote)->bool)->num)
    {(f:num->vote) | (f:num->vote) IN
                     1..(n:num) --> {(A:vote), (B:vote)} /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) /\
                                (f:num->vote) (i:num) = (A:vote)} =
                     (a:num) /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) /\
                                (f:num->vote) (i:num) = (B:vote)} =
                     (b:num) + 1} [7]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [COND_RATOR]),3,6;
    (CARD:((num->vote)->bool)->num)
    {(f:num->vote) | (f:num->vote) IN
                     1..(n:num) --> {(A:vote), (B:vote)} /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                (if (i:num) = (n:num) + 1
                                 then (A:vote)
                                 else (f:num->vote) (i:num)) =
                                (A:vote)} =
                     (a:num) + 1 /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                (if (i:num) = (n:num) + 1
                                 then (A:vote)
                                 else (f:num->vote) (i:num)) =
                                (B:vote)} =
                     (b:num) + 1} =
    (CARD:((num->vote)->bool)->num)
    {(f:num->vote) | (f:num->vote) IN
                     1..(n:num) --> {(A:vote), (B:vote)} /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) /\
                                (f:num->vote) (i:num) = (A:vote)} =
                     (a:num) /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) /\
                                (f:num->vote) (i:num) = (B:vote)} =
                     (b:num) + 1} [8]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [COND_RAND]),3,7;
    (CARD:((num->vote)->bool)->num)
    {(f:num->vote) | (f:num->vote) IN
                     1..(n:num) --> {(A:vote), (B:vote)} /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) /\
                                (if (i:num) = (n:num) + 1
                                 then (F:bool)
                                 else (f:num->vote) (i:num) = (A:vote))} =
                     (a:num) + 1 /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) /\
                                (if (i:num) = (n:num) + 1
                                 then (T:bool)
                                 else (f:num->vote) (i:num) = (B:vote))} +
                     1 =
                     (b:num) + 1} =
    (CARD:((num->vote)->bool)->num)
    {(f:num->vote) | (f:num->vote) IN
                     1..(n:num) --> {(A:vote), (B:vote)} /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) /\
                                (f:num->vote) (i:num) = (A:vote)} =
                     (a:num) + 1 /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) /\
                                (f:num->vote) (i:num) = (B:vote)} =
                     (b:num)} [9]
      by MIZ3_HOL_CONTEXT [""] (SIMP_TAC [IN_NUMSEG_RESTRICT_FALSE; LE_REFL; EQ_ADD_RCANCEL]),3;
    (CARD:((num->vote)->bool)->num)
    {(f:num->vote) | (f:num->vote) IN
                     1..(n:num) --> {(A:vote), (B:vote)} /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                (if (i:num) = (n:num) + 1
                                 then (F:bool)
                                 else (f:num->vote) (i:num) = (A:vote))} =
                     (a:num) + 1 /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                (if (i:num) = (n:num) + 1
                                 then (T:bool)
                                 else (f:num->vote) (i:num) = (B:vote))} =
                     (b:num) + 1} =
    (CARD:((num->vote)->bool)->num)
    {(f:num->vote) | (f:num->vote) IN
                     1..(n:num) --> {(A:vote), (B:vote)} /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) /\
                                (f:num->vote) (i:num) = (A:vote)} =
                     (a:num) + 1 /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) /\
                                (f:num->vote) (i:num) = (B:vote)} =
                     (b:num)} [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [CARD_NUMSEG_RESTRICT_SUC]),3,9;
    (CARD:((num->vote)->bool)->num)
    {(f:num->vote) | (f:num->vote) IN
                     1..(n:num) --> {(A:vote), (B:vote)} /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                (if (i:num) = (n:num) + 1
                                 then (B:vote) = (A:vote)
                                 else (f:num->vote) (i:num) = (A:vote))} =
                     (a:num) + 1 /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                (if (i:num) = (n:num) + 1
                                 then (B:vote) = (B:vote)
                                 else (f:num->vote) (i:num) = (B:vote))} =
                     (b:num) + 1} =
    (CARD:((num->vote)->bool)->num)
    {(f:num->vote) | (f:num->vote) IN
                     1..(n:num) --> {(A:vote), (B:vote)} /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) /\
                                (f:num->vote) (i:num) = (A:vote)} =
                     (a:num) + 1 /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) /\
                                (f:num->vote) (i:num) = (B:vote)} =
                     (b:num)} [11]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [vote_DISTINCT]),3,10;
    (CARD:((num->vote)->bool)->num)
    {(f:num->vote) | (f:num->vote) IN
                     1..(n:num) --> {(A:vote), (B:vote)} /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                (if (i:num) = (n:num) + 1
                                 then ((=):vote->vote->bool) (B:vote)
                                 else ((=):vote->vote->bool)
                                      ((f:num->vote) (i:num)))
                                (A:vote)} =
                     (a:num) + 1 /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                (if (i:num) = (n:num) + 1
                                 then ((=):vote->vote->bool) (B:vote)
                                 else ((=):vote->vote->bool)
                                      ((f:num->vote) (i:num)))
                                (B:vote)} =
                     (b:num) + 1} =
    (CARD:((num->vote)->bool)->num)
    {(f:num->vote) | (f:num->vote) IN
                     1..(n:num) --> {(A:vote), (B:vote)} /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) /\
                                (f:num->vote) (i:num) = (A:vote)} =
                     (a:num) + 1 /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) /\
                                (f:num->vote) (i:num) = (B:vote)} =
                     (b:num)} [12]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [COND_RATOR]),3,11;
    (CARD:((num->vote)->bool)->num)
    {(f:num->vote) | (f:num->vote) IN
                     1..(n:num) --> {(A:vote), (B:vote)} /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                (if (i:num) = (n:num) + 1
                                 then (B:vote)
                                 else (f:num->vote) (i:num)) =
                                (A:vote)} =
                     (a:num) + 1 /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                (if (i:num) = (n:num) + 1
                                 then (B:vote)
                                 else (f:num->vote) (i:num)) =
                                (B:vote)} =
                     (b:num) + 1} =
    (CARD:((num->vote)->bool)->num)
    {(f:num->vote) | (f:num->vote) IN
                     1..(n:num) --> {(A:vote), (B:vote)} /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) /\
                                (f:num->vote) (i:num) = (A:vote)} =
                     (a:num) + 1 /\
                     (CARD:(num->bool)->num)
                     {(i:num) | (i:num) IN 1..(n:num) /\
                                (f:num->vote) (i:num) = (B:vote)} =
                     (b:num)} [13]
      by MIZ3_HOL_BRANCHES [""] 1 (ONCE_REWRITE_TAC [COND_RAND]),3,12;
    ((((=) :num->num->bool)
    ((((+) :num->num->num)
    ((CARD :((num->vote)->bool)->num)
    ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
    (\(v :num->vote).
    (((?) :((num->vote)->bool)->bool)
    (\(f :num->vote).
    ((((SETSPEC :(num->vote)->bool->(num->vote)->bool) (v :num->vote))
     ((((/\) :bool->bool->bool)
       ((((IN) :(num->vote)->((num->vote)->bool)->bool) (f :num->vote))
        ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
          ((((..) :num->num->num->bool)
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
           (n :num)))
         ((((INSERT) :vote->(vote->bool)->vote->bool) (A :vote))
          ((((INSERT) :vote->(vote->bool)->vote->bool) (B :vote))
           (EMPTY :vote->bool))))))
      ((((/\) :bool->bool->bool)
        ((((=) :num->num->bool)
          ((CARD :(num->bool)->num)
           ((GSPEC :(num->bool)->num->bool)
            (\(v :num).
             (((?) :(num->bool)->bool)
              (\(i :num).
               ((((SETSPEC :num->bool->num->bool) (v :num))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :num->(num->bool)->bool) (i :num))
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))))))
                  ((((=) :vote->vote->bool)
                    ((((COND :bool->vote->vote->vote)
                       ((((=) :num->num->bool) (i :num))
                        ((((+) :num->num->num) (n :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))) (A :vote))
                     ((f :num->vote) (i :num)))) (A :vote)))) (i :num))))))))
         ((((+) :num->num->num) (a :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
       ((((=) :num->num->bool)
         ((CARD :(num->bool)->num)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(i :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (i :num))
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    ((((+) :num->num->num) (n :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 ((((=) :vote->vote->bool)
                   ((((COND :bool->vote->vote->vote)
                      ((((=) :num->num->bool) (i :num))
                       ((((+) :num->num->num) (n :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))) (A :vote))
                    ((f :num->vote) (i :num)))) (B :vote)))) (i :num))))))))
        ((((+) :num->num->num) (b :num))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
    (f :num->vote))))))))
    ((CARD :((num->vote)->bool)->num)
    ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
    (\(v :num->vote).
    (((?) :((num->vote)->bool)->bool)
    (\(f :num->vote).
    ((((SETSPEC :(num->vote)->bool->(num->vote)->bool) (v :num->vote))
    ((((/\) :bool->bool->bool)
      ((((IN) :(num->vote)->((num->vote)->bool)->bool) (f :num->vote))
       ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
         ((((..) :num->num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          (n :num)))
        ((((INSERT) :vote->(vote->bool)->vote->bool) (A :vote))
         ((((INSERT) :vote->(vote->bool)->vote->bool) (B :vote))
          (EMPTY :vote->bool))))))
     ((((/\) :bool->bool->bool)
       ((((=) :num->num->bool)
         ((CARD :(num->bool)->num)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(i :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (i :num))
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    ((((+) :num->num->num) (n :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                 ((((=) :vote->vote->bool)
                   ((((COND :bool->vote->vote->vote)
                      ((((=) :num->num->bool) (i :num))
                       ((((+) :num->num->num) (n :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))) (B :vote))
                    ((f :num->vote) (i :num)))) (A :vote)))) (i :num))))))))
        ((((+) :num->num->num) (a :num))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
      ((((=) :num->num->bool)
        ((CARD :(num->bool)->num)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(i :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((/\) :bool->bool->bool)
                 ((((IN) :num->(num->bool)->bool) (i :num))
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   ((((+) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
                ((((=) :vote->vote->bool)
                  ((((COND :bool->vote->vote->vote)
                     ((((=) :num->num->bool) (i :num))
                      ((((+) :num->num->num) (n :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))))) (B :vote))
                   ((f :num->vote) (i :num)))) (B :vote)))) (i :num))))))))
       ((((+) :num->num->num) (b :num))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
    (f :num->vote)))))))))
    ((((+) :num->num->num)
    ((CARD :((num->vote)->bool)->num)
    ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
    (\(v :num->vote).
    (((?) :((num->vote)->bool)->bool)
    (\(f :num->vote).
    ((((SETSPEC :(num->vote)->bool->(num->vote)->bool) (v :num->vote))
    ((((/\) :bool->bool->bool)
      ((((IN) :(num->vote)->((num->vote)->bool)->bool) (f :num->vote))
       ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
         ((((..) :num->num->num->bool)
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
          (n :num)))
        ((((INSERT) :vote->(vote->bool)->vote->bool) (A :vote))
         ((((INSERT) :vote->(vote->bool)->vote->bool) (B :vote))
          (EMPTY :vote->bool))))))
     ((((/\) :bool->bool->bool)
       ((((=) :num->num->bool)
         ((CARD :(num->bool)->num)
          ((GSPEC :(num->bool)->num->bool)
           (\(v :num).
            (((?) :(num->bool)->bool)
             (\(i :num).
              ((((SETSPEC :num->bool->num->bool) (v :num))
                ((((/\) :bool->bool->bool)
                  ((((IN) :num->(num->bool)->bool) (i :num))
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (n :num))))
                 ((((=) :vote->vote->bool) ((f :num->vote) (i :num)))
                  (A :vote)))) (i :num)))))))) (a :num)))
      ((((=) :num->num->bool)
        ((CARD :(num->bool)->num)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(i :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((/\) :bool->bool->bool)
                 ((((IN) :num->(num->bool)->bool) (i :num))
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (n :num))))
                ((((=) :vote->vote->bool) ((f :num->vote) (i :num)))
                 (B :vote)))) (i :num))))))))
       ((((+) :num->num->num) (b :num))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
    (f :num->vote))))))))
    ((CARD :((num->vote)->bool)->num)
    ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
    (\(v :num->vote).
    (((?) :((num->vote)->bool)->bool)
    (\(f :num->vote).
    ((((SETSPEC :(num->vote)->bool->(num->vote)->bool) (v :num->vote))
    ((((/\) :bool->bool->bool)
     ((((IN) :(num->vote)->((num->vote)->bool)->bool) (f :num->vote))
      ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
        ((((..) :num->num->num->bool)
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))) (n :num)))
       ((((INSERT) :vote->(vote->bool)->vote->bool) (A :vote))
        ((((INSERT) :vote->(vote->bool)->vote->bool) (B :vote))
         (EMPTY :vote->bool))))))
    ((((/\) :bool->bool->bool)
      ((((=) :num->num->bool)
        ((CARD :(num->bool)->num)
         ((GSPEC :(num->bool)->num->bool)
          (\(v :num).
           (((?) :(num->bool)->bool)
            (\(i :num).
             ((((SETSPEC :num->bool->num->bool) (v :num))
               ((((/\) :bool->bool->bool)
                 ((((IN) :num->(num->bool)->bool) (i :num))
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (n :num))))
                ((((=) :vote->vote->bool) ((f :num->vote) (i :num)))
                 (A :vote)))) (i :num))))))))
       ((((+) :num->num->num) (a :num))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
     ((((=) :num->num->bool)
       ((CARD :(num->bool)->num)
        ((GSPEC :(num->bool)->num->bool)
         (\(v :num).
          (((?) :(num->bool)->bool)
           (\(i :num).
            ((((SETSPEC :num->bool->num->bool) (v :num))
              ((((/\) :bool->bool->bool)
                ((((IN) :num->(num->bool)->bool) (i :num))
                 ((((..) :num->num->num->bool)
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                  (n :num))))
               ((((=) :vote->vote->bool) ((f :num->vote) (i :num)))
                (B :vote)))) (i :num)))))))) (b :num)))))
    (f :num->vote))))))))) [14]
      by MIZ3_HOL_BRANCHES [""] 2 (BINOP_TAC),3,8,13;
    ((((=) :num->num->bool)
      ((((+) :num->num->num)
        ((CARD :((num->vote)->bool)->num)
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num)))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               ((((+) :num->num->num) (n :num))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))))
                            ((((=) :vote->vote->bool)
                              ((\(i :num).
                                ((((COND :bool->vote->vote->vote)
                                   ((((=) :num->num->bool) (i :num))
                                    ((((+) :num->num->num) (n :num))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  (A :vote)) ((f :num->vote) (i :num))))
                               (i :num))) (A :vote)))) (i :num))))))))
                   ((((+) :num->num->num) (a :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((=) :num->num->bool)
                   ((CARD :(num->bool)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(i :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (i :num))
                             ((((..) :num->num->num->bool)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              ((((+) :num->num->num) (n :num))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))
                           ((((=) :vote->vote->bool)
                             ((\(i :num).
                               ((((COND :bool->vote->vote->vote)
                                  ((((=) :num->num->bool) (i :num))
                                   ((((+) :num->num->num) (n :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 (A :vote)) ((f :num->vote) (i :num))))
                              (i :num))) (B :vote)))) (i :num))))))))
                  ((((+) :num->num->num) (b :num))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
              (f :num->vote))))))))
       ((CARD :((num->vote)->bool)->num)
        ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
         (\(v :num->vote).
          (((?) :((num->vote)->bool)->bool)
           (\(f :num->vote).
            ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
               (v :num->vote))
              ((((/\) :bool->bool->bool)
                ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                  (f :num->vote))
                 ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (n :num)))
                  ((((INSERT) :vote->(vote->bool)->vote->bool)
                    (A :vote))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (B :vote)) (EMPTY :vote->bool))))))
               ((((/\) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((CARD :(num->bool)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(i :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (i :num))
                             ((((..) :num->num->num->bool)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              ((((+) :num->num->num) (n :num))
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num)))))))
                           ((((=) :vote->vote->bool)
                             ((\(i :num).
                               ((((COND :bool->vote->vote->vote)
                                  ((((=) :num->num->bool) (i :num))
                                   ((((+) :num->num->num) (n :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 (B :vote)) ((f :num->vote) (i :num))))
                              (i :num))) (A :vote)))) (i :num))))))))
                  ((((+) :num->num->num) (a :num))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                ((((=) :num->num->bool)
                  ((CARD :(num->bool)->num)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(i :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (i :num))
                            ((((..) :num->num->num->bool)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))
                             ((((+) :num->num->num) (n :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))))))
                          ((((=) :vote->vote->bool)
                            ((\(i :num).
                              ((((COND :bool->vote->vote->vote)
                                 ((((=) :num->num->bool) (i :num))
                                  ((((+) :num->num->num) (n :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))
                                (B :vote)) ((f :num->vote) (i :num))))
                             (i :num))) (B :vote)))) (i :num))))))))
                 ((((+) :num->num->num) (b :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
             (f :num->vote)))))))))
     ((((+) :num->num->num)
       ((CARD :((num->vote)->bool)->num)
        ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
         (\(v :num->vote).
          (((?) :((num->vote)->bool)->bool)
           (\(f :num->vote).
            ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
               (v :num->vote))
              ((((/\) :bool->bool->bool)
                ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                  (f :num->vote))
                 ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (n :num)))
                  ((((INSERT) :vote->(vote->bool)->vote->bool)
                    (A :vote))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (B :vote)) (EMPTY :vote->bool))))))
               ((((/\) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((CARD :(num->bool)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(i :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (i :num))
                             ((((..) :num->num->num->bool)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              (n :num))))
                           ((((=) :vote->vote->bool)
                             ((f :num->vote) (i :num))) (A :vote))))
                         (i :num)))))))) (a :num)))
                ((((=) :num->num->bool)
                  ((CARD :(num->bool)->num)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(i :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (i :num))
                            ((((..) :num->num->num->bool)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))) (n :num))))
                          ((((=) :vote->vote->bool)
                            ((f :num->vote) (i :num))) (B :vote))))
                        (i :num))))))))
                 ((((+) :num->num->num) (b :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
             (f :num->vote))))))))
      ((CARD :((num->vote)->bool)->num)
       ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
        (\(v :num->vote).
         (((?) :((num->vote)->bool)->bool)
          (\(f :num->vote).
           ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
              (v :num->vote))
             ((((/\) :bool->bool->bool)
               ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                 (f :num->vote))
                ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (n :num)))
                 ((((INSERT) :vote->(vote->bool)->vote->bool)
                   (A :vote))
                  ((((INSERT) :vote->(vote->bool)->vote->bool)
                    (B :vote)) (EMPTY :vote->bool))))))
              ((((/\) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((CARD :(num->bool)->num)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(i :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (i :num))
                            ((((..) :num->num->num->bool)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))) (n :num))))
                          ((((=) :vote->vote->bool)
                            ((f :num->vote) (i :num))) (A :vote))))
                        (i :num))))))))
                 ((((+) :num->num->num) (a :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((((=) :num->num->bool)
                 ((CARD :(num->bool)->num)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(i :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (i :num))
                           ((((..) :num->num->num->bool)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))) (n :num))))
                         ((((=) :vote->vote->bool)
                           ((f :num->vote) (i :num))) (B :vote))))
                       (i :num)))))))) (b :num))))) (f :num->vote))))))))) [15]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [])),3,14;
    ((((=) :num->num->bool)
      ((CARD :((num->vote)->bool)->num)
       ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
        (\(v :num->vote).
         (((?) :((num->vote)->bool)->bool)
          (\(f :num->vote).
           ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
              (v :num->vote))
             ((((/\) :bool->bool->bool)
               ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                 (f :num->vote))
                ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   ((((+) :num->num->num) (n :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((INSERT) :vote->(vote->bool)->vote->bool)
                   (A :vote))
                  ((((INSERT) :vote->(vote->bool)->vote->bool)
                    (B :vote)) (EMPTY :vote->bool))))))
              ((((/\) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((CARD :(num->bool)->num)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(i :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (i :num))
                            ((((..) :num->num->num->bool)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num))))
                             ((((+) :num->num->num) (n :num))
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))))))
                          ((((=) :vote->vote->bool)
                            ((f :num->vote) (i :num))) (A :vote))))
                        (i :num))))))))
                 ((((+) :num->num->num) (a :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((((=) :num->num->bool)
                 ((CARD :(num->bool)->num)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(i :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (i :num))
                           ((((..) :num->num->num->bool)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num))))
                            ((((+) :num->num->num) (n :num))
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))))))
                         ((((=) :vote->vote->bool)
                           ((f :num->vote) (i :num))) (B :vote))))
                       (i :num))))))))
                ((((+) :num->num->num) (b :num))
                 ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
            (f :num->vote))))))))
     ((((+) :num->num->num)
       ((CARD :((num->vote)->bool)->num)
        ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
         (\(v :num->vote).
          (((?) :((num->vote)->bool)->bool)
           (\(f :num->vote).
            ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
               (v :num->vote))
              ((((/\) :bool->bool->bool)
                ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                  (f :num->vote))
                 ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                   ((((..) :num->num->num->bool)
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                    (n :num)))
                  ((((INSERT) :vote->(vote->bool)->vote->bool)
                    (A :vote))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (B :vote)) (EMPTY :vote->bool))))))
               ((((/\) :bool->bool->bool)
                 ((((=) :num->num->bool)
                   ((CARD :(num->bool)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(i :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (i :num))
                             ((((..) :num->num->num->bool)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              (n :num))))
                           ((((=) :vote->vote->bool)
                             ((f :num->vote) (i :num))) (A :vote))))
                         (i :num)))))))) (a :num)))
                ((((=) :num->num->bool)
                  ((CARD :(num->bool)->num)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(i :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (i :num))
                            ((((..) :num->num->num->bool)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))) (n :num))))
                          ((((=) :vote->vote->bool)
                            ((f :num->vote) (i :num))) (B :vote))))
                        (i :num))))))))
                 ((((+) :num->num->num) (b :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
             (f :num->vote))))))))
      ((CARD :((num->vote)->bool)->num)
       ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
        (\(v :num->vote).
         (((?) :((num->vote)->bool)->bool)
          (\(f :num->vote).
           ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
              (v :num->vote))
             ((((/\) :bool->bool->bool)
               ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                 (f :num->vote))
                ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                  ((((..) :num->num->num->bool)
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))
                   (n :num)))
                 ((((INSERT) :vote->(vote->bool)->vote->bool)
                   (A :vote))
                  ((((INSERT) :vote->(vote->bool)->vote->bool)
                    (B :vote)) (EMPTY :vote->bool))))))
              ((((/\) :bool->bool->bool)
                ((((=) :num->num->bool)
                  ((CARD :(num->bool)->num)
                   ((GSPEC :(num->bool)->num->bool)
                    (\(v :num).
                     (((?) :(num->bool)->bool)
                      (\(i :num).
                       ((((SETSPEC :num->bool->num->bool) (v :num))
                         ((((/\) :bool->bool->bool)
                           ((((IN) :num->(num->bool)->bool) (i :num))
                            ((((..) :num->num->num->bool)
                              ((NUMERAL :num->num)
                               ((BIT1 :num->num) (_0 :num)))) (n :num))))
                          ((((=) :vote->vote->bool)
                            ((f :num->vote) (i :num))) (A :vote))))
                        (i :num))))))))
                 ((((+) :num->num->num) (a :num))
                  ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
               ((((=) :num->num->bool)
                 ((CARD :(num->bool)->num)
                  ((GSPEC :(num->bool)->num->bool)
                   (\(v :num).
                    (((?) :(num->bool)->bool)
                     (\(i :num).
                      ((((SETSPEC :num->bool->num->bool) (v :num))
                        ((((/\) :bool->bool->bool)
                          ((((IN) :num->(num->bool)->bool) (i :num))
                           ((((..) :num->num->num->bool)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))) (n :num))))
                         ((((=) :vote->vote->bool)
                           ((f :num->vote) (i :num))) (B :vote))))
                       (i :num)))))))) (b :num))))) (f :num->vote))))))))) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (GEN_REWRITE_TAC LAND_CONV [COUNTING_LEMMA]),3,15;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (CONV_TAC (ONCE_DEPTH_CONV let_CONV)),3,16;
  ((((=) :num->num->bool)
    (((LET :(num->num)->num->num)
      (\(n :num).
       ((LET_END :num->num)
        ((CARD :((num->vote)->bool)->num)
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num)))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (n :num))))
                            ((((=) :vote->vote->bool)
                              ((f :num->vote) (i :num))) (A :vote))))
                          (i :num))))))))
                   ((((+) :num->num->num) (a :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((=) :num->num->bool)
                   ((CARD :(num->bool)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(i :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (i :num))
                             ((((..) :num->num->num->bool)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              (n :num))))
                           ((((=) :vote->vote->bool)
                             ((f :num->vote) (i :num))) (B :vote))))
                         (i :num))))))))
                  ((((+) :num->num->num) (b :num))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
              (f :num->vote))))))))))
     ((((+) :num->num->num)
       ((((+) :num->num->num) (a :num))
        ((((+) :num->num->num) (b :num))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
   ((((+) :num->num->num)
     (((LET :(num->num)->num->num)
       (\(n :num).
        ((LET_END :num->num)
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (A :vote))))
                           (i :num)))))))) (a :num)))
                  ((((=) :num->num->bool)
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (n :num))))
                            ((((=) :vote->vote->bool)
                              ((f :num->vote) (i :num))) (B :vote))))
                          (i :num))))))))
                   ((((+) :num->num->num) (b :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
               (f :num->vote))))))))))
      ((((+) :num->num->num) (a :num))
       ((((+) :num->num->num) (b :num))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
    (((LET :(num->num)->num->num)
      (\(n :num).
       ((LET_END :num->num)
        ((CARD :((num->vote)->bool)->num)
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num)))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (n :num))))
                            ((((=) :vote->vote->bool)
                              ((f :num->vote) (i :num))) (A :vote))))
                          (i :num))))))))
                   ((((+) :num->num->num) (a :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((=) :num->num->bool)
                   ((CARD :(num->bool)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(i :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (i :num))
                             ((((..) :num->num->num->bool)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              (n :num))))
                           ((((=) :vote->vote->bool)
                             ((f :num->vote) (i :num))) (B :vote))))
                         (i :num)))))))) (b :num))))) (f :num->vote))))))))))
     ((((+) :num->num->num) (a :num))
      ((((+) :num->num->num) (b :num))
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))) [17]
    by MIZ3_HOL_BRANCHES [] 1 (ABBREV_TAC (parse_term "n = a + b + 1")),2;
  ((((=) :num->num->bool)
    (((LET :(num->num)->num->num)
      (\(n :num).
       ((LET_END :num->num)
        ((CARD :((num->vote)->bool)->num)
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num)))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (n :num))))
                            ((((=) :vote->vote->bool)
                              ((f :num->vote) (i :num))) (A :vote))))
                          (i :num))))))))
                   ((((+) :num->num->num) (a :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((=) :num->num->bool)
                   ((CARD :(num->bool)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(i :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (i :num))
                             ((((..) :num->num->num->bool)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              (n :num))))
                           ((((=) :vote->vote->bool)
                             ((f :num->vote) (i :num))) (B :vote))))
                         (i :num))))))))
                  ((((+) :num->num->num) (b :num))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
              (f :num->vote))))))))))
     ((((+) :num->num->num)
       ((((+) :num->num->num) (a :num))
        ((((+) :num->num->num) (b :num))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
      ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
   ((((+) :num->num->num)
     (((LET :(num->num)->num->num)
       (\(n :num).
        ((LET_END :num->num)
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (A :vote))))
                           (i :num)))))))) (a :num)))
                  ((((=) :num->num->bool)
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (n :num))))
                            ((((=) :vote->vote->bool)
                              ((f :num->vote) (i :num))) (B :vote))))
                          (i :num))))))))
                   ((((+) :num->num->num) (b :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
               (f :num->vote))))))))))
      ((((+) :num->num->num) (a :num))
       ((((+) :num->num->num) (b :num))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
    (((LET :(num->num)->num->num)
      (\(n :num).
       ((LET_END :num->num)
        ((CARD :((num->vote)->bool)->num)
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num)))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (n :num))))
                            ((((=) :vote->vote->bool)
                              ((f :num->vote) (i :num))) (A :vote))))
                          (i :num))))))))
                   ((((+) :num->num->num) (a :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((=) :num->num->bool)
                   ((CARD :(num->bool)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(i :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (i :num))
                             ((((..) :num->num->num->bool)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              (n :num))))
                           ((((=) :vote->vote->bool)
                             ((f :num->vote) (i :num))) (B :vote))))
                         (i :num)))))))) (b :num))))) (f :num->vote))))))))))
     ((((+) :num->num->num)
       ((((+) :num->num->num) (a :num))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))) (b :num))))) [18]
    by MIZ3_HOL_BRANCHES [] 1 (SUBST1_TAC (ARITH_RULE (parse_term "(a + 1) + b = a + b + 1"))),17;
  ((((=) :num->num->bool)
    (((LET :(num->num)->num->num)
      (\(n :num).
       ((LET_END :num->num)
        ((CARD :((num->vote)->bool)->num)
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num)))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (n :num))))
                            ((((=) :vote->vote->bool)
                              ((f :num->vote) (i :num))) (A :vote))))
                          (i :num))))))))
                   ((((+) :num->num->num) (a :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((=) :num->num->bool)
                   ((CARD :(num->bool)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(i :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (i :num))
                             ((((..) :num->num->num->bool)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              (n :num))))
                           ((((=) :vote->vote->bool)
                             ((f :num->vote) (i :num))) (B :vote))))
                         (i :num))))))))
                  ((((+) :num->num->num) (b :num))
                   ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
              (f :num->vote))))))))))
     ((((+) :num->num->num)
       ((((+) :num->num->num) (a :num))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
      ((((+) :num->num->num) (b :num))
       ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
   ((((+) :num->num->num)
     (((LET :(num->num)->num->num)
       (\(n :num).
        ((LET_END :num->num)
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (A :vote))))
                           (i :num)))))))) (a :num)))
                  ((((=) :num->num->bool)
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (n :num))))
                            ((((=) :vote->vote->bool)
                              ((f :num->vote) (i :num))) (B :vote))))
                          (i :num))))))))
                   ((((+) :num->num->num) (b :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))))
               (f :num->vote))))))))))
      ((((+) :num->num->num) (a :num))
       ((((+) :num->num->num) (b :num))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
    (((LET :(num->num)->num->num)
      (\(n :num).
       ((LET_END :num->num)
        ((CARD :((num->vote)->bool)->num)
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num)))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (n :num))))
                            ((((=) :vote->vote->bool)
                              ((f :num->vote) (i :num))) (A :vote))))
                          (i :num))))))))
                   ((((+) :num->num->num) (a :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((=) :num->num->bool)
                   ((CARD :(num->bool)->num)
                    ((GSPEC :(num->bool)->num->bool)
                     (\(v :num).
                      (((?) :(num->bool)->bool)
                       (\(i :num).
                        ((((SETSPEC :num->bool->num->bool) (v :num))
                          ((((/\) :bool->bool->bool)
                            ((((IN) :num->(num->bool)->bool) (i :num))
                             ((((..) :num->num->num->bool)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              (n :num))))
                           ((((=) :vote->vote->bool)
                             ((f :num->vote) (i :num))) (B :vote))))
                         (i :num)))))))) (b :num))))) (f :num->vote))))))))))
     ((((+) :num->num->num)
       ((((+) :num->num->num) (a :num))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))) (b :num))))) [19]
    by MIZ3_HOL_BRANCHES [] 1 (SUBST1_TAC (ARITH_RULE (parse_term "(a + 1) + (b + 1) = (a + b + 1) + 1"))),18;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [all_countings]),19;
|miz}));;

let VALID_COUNTINGS_SUC = Miz3_inline.prove
 (`!a b. valid_countings (a + 1) (b + 1) =
                if a <= b then 0
                else valid_countings a (b + 1) + valid_countings (a + 1) b`,
  ("@binding:100/ballot.ml:263:4:VALID_COUNTINGS_SUC:0", {miz|!(a:num) (b:num).
    (valid_countings:num->num->num) ((a:num) + 1) ((b:num) + 1) =
    (if (a:num) <= (b:num)
     then 0
     else (valid_countings:num->num->num) (a:num) ((b:num) + 1) +
          (valid_countings:num->num->num) ((a:num) + 1) (b:num)) [1]
proof
  let a b be num;
  (b:num) < (a:num)
  ==> (valid_countings:num->num->num) ((a:num) + 1) ((b:num) + 1) =
      (if (a:num) <= (b:num)
       then 0
       else (valid_countings:num->num->num) (a:num) ((b:num) + 1) +
            (valid_countings:num->num->num) ((a:num) + 1) (b:num)) [2]
  proof
    assume (b:num) < (a:num) [3];
    (((!) :(num->bool)->bool)
     (\(n :num).
      ((((==>) :bool->bool->bool)
        ((((=) :num->num->bool)
          ((((+) :num->num->num) (a :num))
           ((((+) :num->num->num) (b :num))
            ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
         (n :num)))
       ((((=) :num->num->bool)
         (((LET :(num->num)->num->num)
           (\(n :num).
            ((LET_END :num->num)
             ((CARD :((num->vote)->bool)->num)
              ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
               (\(v :num->vote).
                (((?) :((num->vote)->bool)->bool)
                 (\(f :num->vote).
                  ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                     (v :num->vote))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                        (f :num->vote))
                       ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                         ((((..) :num->num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (n :num)))
                        ((((INSERT) :vote->(vote->bool)->vote->bool)
                          (A :vote))
                         ((((INSERT) :vote->(vote->bool)->vote->bool)
                           (B :vote)) (EMPTY :vote->bool))))))
                     ((((/\) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (n :num))))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (A :vote)))) (i :num))))))))
                        ((((+) :num->num->num) (a :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))))
                      ((((/\) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((CARD :(num->bool)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(i :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :num->(num->bool)->bool)
                                     (i :num))
                                    ((((..) :num->num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))
                                     (n :num))))
                                  ((((=) :vote->vote->bool)
                                    ((f :num->vote) (i :num)))
                                   (B :vote)))) (i :num))))))))
                         ((((+) :num->num->num) (b :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num))))))
                       (((!) :(num->bool)->bool)
                        (\(m :num).
                         ((((==>) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             ((((<=) :num->num->bool)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              (m :num)))
                            ((((<=) :num->num->bool) (m :num))
                             (n :num))))
                          ((((>) :num->num->bool)
                            ((CARD :(num->bool)->num)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(i :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   ((((/\) :bool->bool->bool)
                                     ((((IN) :num->(num->bool)->bool)
                                       (i :num))
                                      ((((..) :num->num->num->bool)
                                        ((NUMERAL :num->num)
                                         ((BIT1 :num->num) (_0 :num))))
                                       (m :num))))
                                    ((((=) :vote->vote->bool)
                                      ((f :num->vote) (i :num)))
                                     (A :vote)))) (i :num))))))))
                           ((CARD :(num->bool)->num)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(i :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  ((((/\) :bool->bool->bool)
                                    ((((IN) :num->(num->bool)->bool)
                                      (i :num))
                                     ((((..) :num->num->num->bool)
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num))))
                                      (m :num))))
                                   ((((=) :vote->vote->bool)
                                     ((f :num->vote) (i :num)))
                                    (B :vote)))) (i :num)))))))))))))))
                   (f :num->vote))))))))))
          ((((+) :num->num->num) (n :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((((+) :num->num->num)
          (((LET :(num->num)->num->num)
            (\(n :num).
             ((LET_END :num->num)
              ((CARD :((num->vote)->bool)->num)
               ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
                (\(v :num->vote).
                 (((?) :((num->vote)->bool)->bool)
                  (\(f :num->vote).
                   ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                      (v :num->vote))
                     ((((/\) :bool->bool->bool)
                       ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                         (f :num->vote))
                        ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                          ((((..) :num->num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (n :num)))
                         ((((INSERT) :vote->(vote->bool)->vote->bool)
                           (A :vote))
                          ((((INSERT) :vote->(vote->bool)->vote->bool)
                            (B :vote)) (EMPTY :vote->bool))))))
                      ((((/\) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((CARD :(num->bool)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(i :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :num->(num->bool)->bool)
                                     (i :num))
                                    ((((..) :num->num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))
                                     (n :num))))
                                  ((((=) :vote->vote->bool)
                                    ((f :num->vote) (i :num)))
                                   (A :vote)))) (i :num))))))))
                         (a :num)))
                       ((((/\) :bool->bool->bool)
                         ((((=) :num->num->bool)
                           ((CARD :(num->bool)->num)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(i :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  ((((/\) :bool->bool->bool)
                                    ((((IN) :num->(num->bool)->bool)
                                      (i :num))
                                     ((((..) :num->num->num->bool)
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num))))
                                      (n :num))))
                                   ((((=) :vote->vote->bool)
                                     ((f :num->vote) (i :num)))
                                    (B :vote)))) (i :num))))))))
                          ((((+) :num->num->num) (b :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num))))))
                        (((!) :(num->bool)->bool)
                         (\(m :num).
                          ((((==>) :bool->bool->bool)
                            ((((/\) :bool->bool->bool)
                              ((((<=) :num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (m :num)))
                             ((((<=) :num->num->bool) (m :num))
                              (n :num))))
                           ((((>) :num->num->bool)
                             ((CARD :(num->bool)->num)
                              ((GSPEC :(num->bool)->num->bool)
                               (\(v :num).
                                (((?) :(num->bool)->bool)
                                 (\(i :num).
                                  ((((SETSPEC :num->bool->num->bool)
                                     (v :num))
                                    ((((/\) :bool->bool->bool)
                                      ((((IN) :num->(num->bool)->bool)
                                        (i :num))
                                       ((((..) :num->num->num->bool)
                                         ((NUMERAL :num->num)
                                          ((BIT1 :num->num) (_0 :num))))
                                        (m :num))))
                                     ((((=) :vote->vote->bool)
                                       ((f :num->vote) (i :num)))
                                      (A :vote)))) (i :num))))))))
                            ((CARD :(num->bool)->num)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(i :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   ((((/\) :bool->bool->bool)
                                     ((((IN) :num->(num->bool)->bool)
                                       (i :num))
                                      ((((..) :num->num->num->bool)
                                        ((NUMERAL :num->num)
                                         ((BIT1 :num->num) (_0 :num))))
                                       (m :num))))
                                    ((((=) :vote->vote->bool)
                                      ((f :num->vote) (i :num)))
                                     (B :vote)))) (i :num)))))))))))))))
                    (f :num->vote)))))))))) (n :num)))
         (((LET :(num->num)->num->num)
           (\(n :num).
            ((LET_END :num->num)
             ((CARD :((num->vote)->bool)->num)
              ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
               (\(v :num->vote).
                (((?) :((num->vote)->bool)->bool)
                 (\(f :num->vote).
                  ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                     (v :num->vote))
                    ((((/\) :bool->bool->bool)
                      ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                        (f :num->vote))
                       ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                         ((((..) :num->num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (n :num)))
                        ((((INSERT) :vote->(vote->bool)->vote->bool)
                          (A :vote))
                         ((((INSERT) :vote->(vote->bool)->vote->bool)
                           (B :vote)) (EMPTY :vote->bool))))))
                     ((((/\) :bool->bool->bool)
                       ((((=) :num->num->bool)
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (n :num))))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (A :vote)))) (i :num))))))))
                        ((((+) :num->num->num) (a :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num))))))
                      ((((/\) :bool->bool->bool)
                        ((((=) :num->num->bool)
                          ((CARD :(num->bool)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(i :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :num->(num->bool)->bool)
                                     (i :num))
                                    ((((..) :num->num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))
                                     (n :num))))
                                  ((((=) :vote->vote->bool)
                                    ((f :num->vote) (i :num)))
                                   (B :vote)))) (i :num))))))))
                         (b :num)))
                       (((!) :(num->bool)->bool)
                        (\(m :num).
                         ((((==>) :bool->bool->bool)
                           ((((/\) :bool->bool->bool)
                             ((((<=) :num->num->bool)
                               ((NUMERAL :num->num)
                                ((BIT1 :num->num) (_0 :num))))
                              (m :num)))
                            ((((<=) :num->num->bool) (m :num))
                             (n :num))))
                          ((((>) :num->num->bool)
                            ((CARD :(num->bool)->num)
                             ((GSPEC :(num->bool)->num->bool)
                              (\(v :num).
                               (((?) :(num->bool)->bool)
                                (\(i :num).
                                 ((((SETSPEC :num->bool->num->bool)
                                    (v :num))
                                   ((((/\) :bool->bool->bool)
                                     ((((IN) :num->(num->bool)->bool)
                                       (i :num))
                                      ((((..) :num->num->num->bool)
                                        ((NUMERAL :num->num)
                                         ((BIT1 :num->num) (_0 :num))))
                                       (m :num))))
                                    ((((=) :vote->vote->bool)
                                      ((f :num->vote) (i :num)))
                                     (A :vote)))) (i :num))))))))
                           ((CARD :(num->bool)->num)
                            ((GSPEC :(num->bool)->num->bool)
                             (\(v :num).
                              (((?) :(num->bool)->bool)
                               (\(i :num).
                                ((((SETSPEC :num->bool->num->bool)
                                   (v :num))
                                  ((((/\) :bool->bool->bool)
                                    ((((IN) :num->(num->bool)->bool)
                                      (i :num))
                                     ((((..) :num->num->num->bool)
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num))))
                                      (m :num))))
                                   ((((=) :vote->vote->bool)
                                     ((f :num->vote) (i :num)))
                                    (B :vote)))) (i :num)))))))))))))))
                   (f :num->vote)))))))))) (n :num))))))) [4]
    proof
      let n be num;
      assume (a:num) + (b:num) + 1 = (n:num) [5];
      ((((=) :num->num->bool)
        ((((+) :num->num->num)
          ((CARD :((num->vote)->bool)->num)
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num)))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (A :vote))))
                            (i :num)))))))) (a :num)))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote))))
                             (i :num))))))))
                      ((((+) :num->num->num) (b :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    ((((/\) :bool->bool->bool)
                      ((((>) :num->num->bool)
                        ((((+) :num->num->num) (a :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       ((((+) :num->num->num) (b :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))))
                     (((!) :(num->bool)->bool)
                      (\(m :num).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((<=) :num->num->bool)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))) (m :num)))
                          ((((<=) :num->num->bool) (m :num)) (n :num))))
                        ((((>) :num->num->bool)
                          ((CARD :(num->bool)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(i :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :num->(num->bool)->bool)
                                     (i :num))
                                    ((((..) :num->num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))
                                     (m :num))))
                                  ((((=) :vote->vote->bool)
                                    ((f :num->vote) (i :num)))
                                   (A :vote)))) (i :num))))))))
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (B :vote)))) (i :num))))))))))))))))
                (f :num->vote))))))))
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (A :vote))))
                           (i :num))))))))
                    ((((+) :num->num->num) (a :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num)))))))) (b :num)))
                   ((((/\) :bool->bool->bool)
                     ((((>) :num->num->bool)
                       ((((+) :num->num->num) (a :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))
                      ((((+) :num->num->num) (b :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    (((!) :(num->bool)->bool)
                     (\(m :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((<=) :num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (m :num)))
                         ((((<=) :num->num->bool) (m :num)) (n :num))))
                       ((((>) :num->num->bool)
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (A :vote)))) (i :num))))))))
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote))))
                              (i :num)))))))))))))))) (f :num->vote)))))))))
       ((((+) :num->num->num)
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (A :vote))))
                           (i :num)))))))) (a :num)))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num))))))))
                     ((((+) :num->num->num) (b :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   (((!) :(num->bool)->bool)
                    (\(m :num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((<=) :num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (m :num)))
                        ((((<=) :num->num->bool) (m :num)) (n :num))))
                      ((((>) :num->num->bool)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (A :vote))))
                              (i :num))))))))
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote))))
                             (i :num))))))))))))))) (f :num->vote))))))))
        ((CARD :((num->vote)->bool)->num)
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num)))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (n :num))))
                            ((((=) :vote->vote->bool)
                              ((f :num->vote) (i :num))) (A :vote))))
                          (i :num))))))))
                   ((((+) :num->num->num) (a :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (B :vote))))
                           (i :num)))))))) (b :num)))
                  (((!) :(num->bool)->bool)
                   (\(m :num).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((<=) :num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (m :num)))
                       ((((<=) :num->num->bool) (m :num)) (n :num))))
                     ((((>) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (A :vote))))
                             (i :num))))))))
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (m :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num))))))))))))))) (f :num->vote))))))))) [6]
        by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [GT; LT_ADD_RCANCEL]),3,5;
      ((((=) :num->num->bool)
        ((((+) :num->num->num)
          ((CARD :((num->vote)->bool)->num)
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num)))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (A :vote))))
                            (i :num)))))))) (a :num)))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote))))
                             (i :num))))))))
                      ((((+) :num->num->num) (b :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    ((((/\) :bool->bool->bool)
                      ((((>) :num->num->bool)
                        ((((+) :num->num->num)
                          ((CARD :(num->bool)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(i :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :num->(num->bool)->bool)
                                     (i :num))
                                    ((((..) :num->num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))
                                     (n :num))))
                                  ((((=) :vote->vote->bool)
                                    ((f :num->vote) (i :num)))
                                   (A :vote)))) (i :num))))))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote))))
                             (i :num)))))))))
                     (((!) :(num->bool)->bool)
                      (\(m :num).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((<=) :num->num->bool)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))) (m :num)))
                          ((((<=) :num->num->bool) (m :num)) (n :num))))
                        ((((>) :num->num->bool)
                          ((CARD :(num->bool)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(i :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :num->(num->bool)->bool)
                                     (i :num))
                                    ((((..) :num->num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))
                                     (m :num))))
                                  ((((=) :vote->vote->bool)
                                    ((f :num->vote) (i :num)))
                                   (A :vote)))) (i :num))))))))
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (B :vote)))) (i :num))))))))))))))))
                (f :num->vote))))))))
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (A :vote))))
                           (i :num))))))))
                    ((((+) :num->num->num) (a :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num)))))))) (b :num)))
                   ((((/\) :bool->bool->bool)
                     ((((>) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (A :vote))))
                             (i :num))))))))
                      ((((+) :num->num->num)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (n :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote))))
                              (i :num))))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    (((!) :(num->bool)->bool)
                     (\(m :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((<=) :num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (m :num)))
                         ((((<=) :num->num->bool) (m :num)) (n :num))))
                       ((((>) :num->num->bool)
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (A :vote)))) (i :num))))))))
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote))))
                              (i :num)))))))))))))))) (f :num->vote)))))))))
       ((((+) :num->num->num)
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (A :vote))))
                           (i :num)))))))) (a :num)))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num))))))))
                     ((((+) :num->num->num) (b :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   (((!) :(num->bool)->bool)
                    (\(m :num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((<=) :num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (m :num)))
                        ((((<=) :num->num->bool) (m :num)) (n :num))))
                      ((((>) :num->num->bool)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (A :vote))))
                              (i :num))))))))
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote))))
                             (i :num))))))))))))))) (f :num->vote))))))))
        ((CARD :((num->vote)->bool)->num)
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num)))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (n :num))))
                            ((((=) :vote->vote->bool)
                              ((f :num->vote) (i :num))) (A :vote))))
                          (i :num))))))))
                   ((((+) :num->num->num) (a :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (B :vote))))
                           (i :num)))))))) (b :num)))
                  (((!) :(num->bool)->bool)
                   (\(m :num).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((<=) :num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (m :num)))
                       ((((<=) :num->num->bool) (m :num)) (n :num))))
                     ((((>) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (A :vote))))
                             (i :num))))))))
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (m :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num))))))))))))))) (f :num->vote))))))))) [7]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC
  [MESON []
     (parse_term "x = a /\\ y = b /\\ P x y <=> x = a /\\ y = b /\\ P a b")]),3,5,6;
      ((((=) :num->num->bool)
        ((((+) :num->num->num)
          ((CARD :((num->vote)->bool)->num)
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num)))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((((+) :num->num->num)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (n :num))))
                                ((((COND :bool->bool->bool->bool)
                                   ((((=) :num->num->bool) (i :num))
                                    ((((+) :num->num->num) (n :num))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  (T :bool))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (A :vote))))) (i :num))))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))))
                     ((((+) :num->num->num) (a :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((COND :bool->bool->bool->bool)
                                  ((((=) :num->num->bool) (i :num))
                                   ((((+) :num->num->num) (n :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 (F :bool))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote)))))
                             (i :num))))))))
                      ((((+) :num->num->num) (b :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    ((((/\) :bool->bool->bool)
                      ((((>) :num->num->bool)
                        ((((+) :num->num->num)
                          ((CARD :(num->bool)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(i :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :num->(num->bool)->bool)
                                     (i :num))
                                    ((((..) :num->num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))
                                     (n :num))))
                                  ((((COND :bool->bool->bool->bool)
                                     ((((=) :num->num->bool) (i :num))
                                      ((((+) :num->num->num) (n :num))
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num))))))
                                    (T :bool))
                                   ((((=) :vote->vote->bool)
                                     ((f :num->vote) (i :num)))
                                    (A :vote))))) (i :num))))))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((COND :bool->bool->bool->bool)
                                  ((((=) :num->num->bool) (i :num))
                                   ((((+) :num->num->num) (n :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 (F :bool))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote)))))
                             (i :num)))))))))
                     (((!) :(num->bool)->bool)
                      (\(m :num).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((<=) :num->num->bool)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))) (m :num)))
                          ((((<=) :num->num->bool) (m :num)) (n :num))))
                        ((((>) :num->num->bool)
                          ((CARD :(num->bool)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(i :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :num->(num->bool)->bool)
                                     (i :num))
                                    ((((..) :num->num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))
                                     (m :num))))
                                  ((((COND :bool->bool->bool->bool)
                                     ((((=) :num->num->bool) (i :num))
                                      ((((+) :num->num->num) (n :num))
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num))))))
                                    (T :bool))
                                   ((((=) :vote->vote->bool)
                                     ((f :num->vote) (i :num)))
                                    (A :vote))))) (i :num))))))))
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((COND :bool->bool->bool->bool)
                                    ((((=) :num->num->bool) (i :num))
                                     ((((+) :num->num->num) (n :num))
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))
                                   (F :bool))
                                  ((((=) :vote->vote->bool)
                                    ((f :num->vote) (i :num)))
                                   (B :vote))))) (i :num))))))))))))))))
                (f :num->vote))))))))
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((COND :bool->bool->bool->bool)
                                ((((=) :num->num->bool) (i :num))
                                 ((((+) :num->num->num) (n :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))
                               (F :bool))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (A :vote)))))
                           (i :num))))))))
                    ((((+) :num->num->num) (a :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((((+) :num->num->num)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (n :num))))
                                ((((COND :bool->bool->bool->bool)
                                   ((((=) :num->num->bool) (i :num))
                                    ((((+) :num->num->num) (n :num))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  (T :bool))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (B :vote))))) (i :num))))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))))
                     ((((+) :num->num->num) (b :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((/\) :bool->bool->bool)
                     ((((>) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((COND :bool->bool->bool->bool)
                                  ((((=) :num->num->bool) (i :num))
                                   ((((+) :num->num->num) (n :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 (F :bool))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (A :vote)))))
                             (i :num))))))))
                      ((((+) :num->num->num)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (n :num))))
                                ((((COND :bool->bool->bool->bool)
                                   ((((=) :num->num->bool) (i :num))
                                    ((((+) :num->num->num) (n :num))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  (T :bool))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (B :vote))))) (i :num))))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    (((!) :(num->bool)->bool)
                     (\(m :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((<=) :num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (m :num)))
                         ((((<=) :num->num->bool) (m :num)) (n :num))))
                       ((((>) :num->num->bool)
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((COND :bool->bool->bool->bool)
                                    ((((=) :num->num->bool) (i :num))
                                     ((((+) :num->num->num) (n :num))
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))
                                   (F :bool))
                                  ((((=) :vote->vote->bool)
                                    ((f :num->vote) (i :num)))
                                   (A :vote))))) (i :num))))))))
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((COND :bool->bool->bool->bool)
                                   ((((=) :num->num->bool) (i :num))
                                    ((((+) :num->num->num) (n :num))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  (T :bool))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (B :vote))))) (i :num))))))))))))))))
               (f :num->vote)))))))))
       ((((+) :num->num->num)
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (A :vote))))
                           (i :num)))))))) (a :num)))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num))))))))
                     ((((+) :num->num->num) (b :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   (((!) :(num->bool)->bool)
                    (\(m :num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((<=) :num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (m :num)))
                        ((((<=) :num->num->bool) (m :num)) (n :num))))
                      ((((>) :num->num->bool)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (A :vote))))
                              (i :num))))))))
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote))))
                             (i :num))))))))))))))) (f :num->vote))))))))
        ((CARD :((num->vote)->bool)->num)
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num)))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (n :num))))
                            ((((=) :vote->vote->bool)
                              ((f :num->vote) (i :num))) (A :vote))))
                          (i :num))))))))
                   ((((+) :num->num->num) (a :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (B :vote))))
                           (i :num)))))))) (b :num)))
                  (((!) :(num->bool)->bool)
                   (\(m :num).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((<=) :num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (m :num)))
                       ((((<=) :num->num->bool) (m :num)) (n :num))))
                     ((((>) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (A :vote))))
                             (i :num))))))))
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (m :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num))))))))))))))) (f :num->vote))))))))) [8]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [IN_NUMSEG_RESTRICT_FALSE; LE_REFL; EQ_ADD_RCANCEL]),3,5,7;
      ((((=) :num->num->bool)
        ((((+) :num->num->num)
          ((CARD :((num->vote)->bool)->num)
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num)))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 ((((+) :num->num->num) (n :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))
                              ((((COND :bool->bool->bool->bool)
                                 ((((=) :num->num->bool) (i :num))
                                  ((((+) :num->num->num) (n :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))
                                (T :bool))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (A :vote)))))
                            (i :num))))))))
                     ((((+) :num->num->num) (a :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  ((((+) :num->num->num) (n :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))))
                               ((((COND :bool->bool->bool->bool)
                                  ((((=) :num->num->bool) (i :num))
                                   ((((+) :num->num->num) (n :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 (F :bool))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote)))))
                             (i :num))))))))
                      ((((+) :num->num->num) (b :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    ((((/\) :bool->bool->bool)
                      ((((>) :num->num->bool)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   ((((+) :num->num->num) (n :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))))
                                ((((COND :bool->bool->bool->bool)
                                   ((((=) :num->num->bool) (i :num))
                                    ((((+) :num->num->num) (n :num))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  (T :bool))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (A :vote))))) (i :num))))))))
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  ((((+) :num->num->num) (n :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))))
                               ((((COND :bool->bool->bool->bool)
                                  ((((=) :num->num->bool) (i :num))
                                   ((((+) :num->num->num) (n :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 (F :bool))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote)))))
                             (i :num)))))))))
                     (((!) :(num->bool)->bool)
                      (\(m :num).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((<=) :num->num->bool)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))) (m :num)))
                          ((((<=) :num->num->bool) (m :num)) (n :num))))
                        ((((>) :num->num->bool)
                          ((CARD :(num->bool)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(i :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :num->(num->bool)->bool)
                                     (i :num))
                                    ((((..) :num->num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))
                                     (m :num))))
                                  ((((COND :bool->bool->bool->bool)
                                     ((((=) :num->num->bool) (i :num))
                                      ((((+) :num->num->num) (n :num))
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num))))))
                                    (T :bool))
                                   ((((=) :vote->vote->bool)
                                     ((f :num->vote) (i :num)))
                                    (A :vote))))) (i :num))))))))
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((COND :bool->bool->bool->bool)
                                    ((((=) :num->num->bool) (i :num))
                                     ((((+) :num->num->num) (n :num))
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))
                                   (F :bool))
                                  ((((=) :vote->vote->bool)
                                    ((f :num->vote) (i :num)))
                                   (B :vote))))) (i :num))))))))))))))))
                (f :num->vote))))))))
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                ((((+) :num->num->num) (n :num))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))
                             ((((COND :bool->bool->bool->bool)
                                ((((=) :num->num->bool) (i :num))
                                 ((((+) :num->num->num) (n :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))
                               (F :bool))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (A :vote)))))
                           (i :num))))))))
                    ((((+) :num->num->num) (a :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 ((((+) :num->num->num) (n :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))
                              ((((COND :bool->bool->bool->bool)
                                 ((((=) :num->num->bool) (i :num))
                                  ((((+) :num->num->num) (n :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))
                                (T :bool))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote)))))
                            (i :num))))))))
                     ((((+) :num->num->num) (b :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((/\) :bool->bool->bool)
                     ((((>) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  ((((+) :num->num->num) (n :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))))
                               ((((COND :bool->bool->bool->bool)
                                  ((((=) :num->num->bool) (i :num))
                                   ((((+) :num->num->num) (n :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 (F :bool))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (A :vote)))))
                             (i :num))))))))
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 ((((+) :num->num->num) (n :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))
                              ((((COND :bool->bool->bool->bool)
                                 ((((=) :num->num->bool) (i :num))
                                  ((((+) :num->num->num) (n :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))
                                (T :bool))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote)))))
                            (i :num)))))))))
                    (((!) :(num->bool)->bool)
                     (\(m :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((<=) :num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (m :num)))
                         ((((<=) :num->num->bool) (m :num)) (n :num))))
                       ((((>) :num->num->bool)
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((COND :bool->bool->bool->bool)
                                    ((((=) :num->num->bool) (i :num))
                                     ((((+) :num->num->num) (n :num))
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))
                                   (F :bool))
                                  ((((=) :vote->vote->bool)
                                    ((f :num->vote) (i :num)))
                                   (A :vote))))) (i :num))))))))
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((COND :bool->bool->bool->bool)
                                   ((((=) :num->num->bool) (i :num))
                                    ((((+) :num->num->num) (n :num))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  (T :bool))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (B :vote))))) (i :num))))))))))))))))
               (f :num->vote)))))))))
       ((((+) :num->num->num)
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (A :vote))))
                           (i :num)))))))) (a :num)))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num))))))))
                     ((((+) :num->num->num) (b :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   (((!) :(num->bool)->bool)
                    (\(m :num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((<=) :num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (m :num)))
                        ((((<=) :num->num->bool) (m :num)) (n :num))))
                      ((((>) :num->num->bool)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (A :vote))))
                              (i :num))))))))
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote))))
                             (i :num))))))))))))))) (f :num->vote))))))))
        ((CARD :((num->vote)->bool)->num)
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num)))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (n :num))))
                            ((((=) :vote->vote->bool)
                              ((f :num->vote) (i :num))) (A :vote))))
                          (i :num))))))))
                   ((((+) :num->num->num) (a :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (B :vote))))
                           (i :num)))))))) (b :num)))
                  (((!) :(num->bool)->bool)
                   (\(m :num).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((<=) :num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (m :num)))
                       ((((<=) :num->num->bool) (m :num)) (n :num))))
                     ((((>) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (A :vote))))
                             (i :num))))))))
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (m :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num))))))))))))))) (f :num->vote))))))))) [9]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [CARD_NUMSEG_RESTRICT_SUC]),3,5,8;
      ((((=) :num->num->bool)
        ((((+) :num->num->num)
          ((CARD :((num->vote)->bool)->num)
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num)))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 ((((+) :num->num->num) (n :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))
                              ((((COND :bool->bool->bool->bool)
                                 ((((=) :num->num->bool) (i :num))
                                  ((((+) :num->num->num) (n :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))
                                (T :bool))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (A :vote)))))
                            (i :num))))))))
                     ((((+) :num->num->num) (a :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  ((((+) :num->num->num) (n :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))))
                               ((((COND :bool->bool->bool->bool)
                                  ((((=) :num->num->bool) (i :num))
                                   ((((+) :num->num->num) (n :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 (F :bool))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote)))))
                             (i :num))))))))
                      ((((+) :num->num->num) (b :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    (((!) :(num->bool)->bool)
                     (\(m :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((<=) :num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (m :num)))
                         ((((<=) :num->num->bool) (m :num))
                          ((((+) :num->num->num) (n :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))))
                       ((((>) :num->num->bool)
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((COND :bool->bool->bool->bool)
                                    ((((=) :num->num->bool) (i :num))
                                     ((((+) :num->num->num) (n :num))
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))
                                   (T :bool))
                                  ((((=) :vote->vote->bool)
                                    ((f :num->vote) (i :num)))
                                   (A :vote))))) (i :num))))))))
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((COND :bool->bool->bool->bool)
                                   ((((=) :num->num->bool) (i :num))
                                    ((((+) :num->num->num) (n :num))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  (F :bool))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (B :vote))))) (i :num)))))))))))))))
                (f :num->vote))))))))
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                ((((+) :num->num->num) (n :num))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))
                             ((((COND :bool->bool->bool->bool)
                                ((((=) :num->num->bool) (i :num))
                                 ((((+) :num->num->num) (n :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))
                               (F :bool))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (A :vote)))))
                           (i :num))))))))
                    ((((+) :num->num->num) (a :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 ((((+) :num->num->num) (n :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))
                              ((((COND :bool->bool->bool->bool)
                                 ((((=) :num->num->bool) (i :num))
                                  ((((+) :num->num->num) (n :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))
                                (T :bool))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote)))))
                            (i :num))))))))
                     ((((+) :num->num->num) (b :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   (((!) :(num->bool)->bool)
                    (\(m :num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((<=) :num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (m :num)))
                        ((((<=) :num->num->bool) (m :num))
                         ((((+) :num->num->num) (n :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      ((((>) :num->num->bool)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((COND :bool->bool->bool->bool)
                                   ((((=) :num->num->bool) (i :num))
                                    ((((+) :num->num->num) (n :num))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  (F :bool))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (A :vote))))) (i :num))))))))
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((COND :bool->bool->bool->bool)
                                  ((((=) :num->num->bool) (i :num))
                                   ((((+) :num->num->num) (n :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 (T :bool))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote)))))
                             (i :num))))))))))))))) (f :num->vote)))))))))
       ((((+) :num->num->num)
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (A :vote))))
                           (i :num)))))))) (a :num)))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num))))))))
                     ((((+) :num->num->num) (b :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   (((!) :(num->bool)->bool)
                    (\(m :num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((<=) :num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (m :num)))
                        ((((<=) :num->num->bool) (m :num)) (n :num))))
                      ((((>) :num->num->bool)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (A :vote))))
                              (i :num))))))))
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote))))
                             (i :num))))))))))))))) (f :num->vote))))))))
        ((CARD :((num->vote)->bool)->num)
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num)))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (n :num))))
                            ((((=) :vote->vote->bool)
                              ((f :num->vote) (i :num))) (A :vote))))
                          (i :num))))))))
                   ((((+) :num->num->num) (a :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (B :vote))))
                           (i :num)))))))) (b :num)))
                  (((!) :(num->bool)->bool)
                   (\(m :num).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((<=) :num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (m :num)))
                       ((((<=) :num->num->bool) (m :num)) (n :num))))
                     ((((>) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (A :vote))))
                             (i :num))))))))
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (m :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num))))))))))))))) (f :num->vote))))))))) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FORALL_RANGE_SUC]),3,5,9;
      ((((=) :num->num->bool)
        ((((+) :num->num->num)
          ((CARD :((num->vote)->bool)->num)
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num)))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 ((((+) :num->num->num) (n :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))
                              ((((COND :bool->bool->bool->bool)
                                 ((((=) :num->num->bool) (i :num))
                                  ((((+) :num->num->num) (n :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))
                                ((((=) :vote->vote->bool) (A :vote))
                                 (A :vote)))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (A :vote)))))
                            (i :num))))))))
                     ((((+) :num->num->num) (a :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  ((((+) :num->num->num) (n :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))))
                               ((((COND :bool->bool->bool->bool)
                                  ((((=) :num->num->bool) (i :num))
                                   ((((+) :num->num->num) (n :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 ((((=) :vote->vote->bool) (A :vote))
                                  (B :vote)))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote)))))
                             (i :num))))))))
                      ((((+) :num->num->num) (b :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    (((!) :(num->bool)->bool)
                     (\(m :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((<=) :num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (m :num)))
                         ((((<=) :num->num->bool) (m :num))
                          ((((+) :num->num->num) (n :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))))
                       ((((>) :num->num->bool)
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((COND :bool->bool->bool->bool)
                                    ((((=) :num->num->bool) (i :num))
                                     ((((+) :num->num->num) (n :num))
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))
                                   ((((=) :vote->vote->bool) (A :vote))
                                    (A :vote)))
                                  ((((=) :vote->vote->bool)
                                    ((f :num->vote) (i :num)))
                                   (A :vote))))) (i :num))))))))
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((COND :bool->bool->bool->bool)
                                   ((((=) :num->num->bool) (i :num))
                                    ((((+) :num->num->num) (n :num))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  ((((=) :vote->vote->bool) (A :vote))
                                   (B :vote)))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (B :vote))))) (i :num)))))))))))))))
                (f :num->vote))))))))
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                ((((+) :num->num->num) (n :num))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))
                             ((((COND :bool->bool->bool->bool)
                                ((((=) :num->num->bool) (i :num))
                                 ((((+) :num->num->num) (n :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))
                               ((((=) :vote->vote->bool) (B :vote))
                                (A :vote)))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (A :vote)))))
                           (i :num))))))))
                    ((((+) :num->num->num) (a :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 ((((+) :num->num->num) (n :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))
                              ((((COND :bool->bool->bool->bool)
                                 ((((=) :num->num->bool) (i :num))
                                  ((((+) :num->num->num) (n :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))
                                ((((=) :vote->vote->bool) (B :vote))
                                 (B :vote)))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote)))))
                            (i :num))))))))
                     ((((+) :num->num->num) (b :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   (((!) :(num->bool)->bool)
                    (\(m :num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((<=) :num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (m :num)))
                        ((((<=) :num->num->bool) (m :num))
                         ((((+) :num->num->num) (n :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      ((((>) :num->num->bool)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((COND :bool->bool->bool->bool)
                                   ((((=) :num->num->bool) (i :num))
                                    ((((+) :num->num->num) (n :num))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  ((((=) :vote->vote->bool) (B :vote))
                                   (A :vote)))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (A :vote))))) (i :num))))))))
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((COND :bool->bool->bool->bool)
                                  ((((=) :num->num->bool) (i :num))
                                   ((((+) :num->num->num) (n :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 ((((=) :vote->vote->bool) (B :vote))
                                  (B :vote)))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote)))))
                             (i :num))))))))))))))) (f :num->vote)))))))))
       ((((+) :num->num->num)
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (A :vote))))
                           (i :num)))))))) (a :num)))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num))))))))
                     ((((+) :num->num->num) (b :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   (((!) :(num->bool)->bool)
                    (\(m :num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((<=) :num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (m :num)))
                        ((((<=) :num->num->bool) (m :num)) (n :num))))
                      ((((>) :num->num->bool)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (A :vote))))
                              (i :num))))))))
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote))))
                             (i :num))))))))))))))) (f :num->vote))))))))
        ((CARD :((num->vote)->bool)->num)
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num)))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (n :num))))
                            ((((=) :vote->vote->bool)
                              ((f :num->vote) (i :num))) (A :vote))))
                          (i :num))))))))
                   ((((+) :num->num->num) (a :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (B :vote))))
                           (i :num)))))))) (b :num)))
                  (((!) :(num->bool)->bool)
                   (\(m :num).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((<=) :num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (m :num)))
                       ((((<=) :num->num->bool) (m :num)) (n :num))))
                     ((((>) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (A :vote))))
                             (i :num))))))))
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (m :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num))))))))))))))) (f :num->vote))))))))) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [vote_DISTINCT]),3,5,10;
      ((((=) :num->num->bool)
        ((((+) :num->num->num)
          ((CARD :((num->vote)->bool)->num)
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num)))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 ((((+) :num->num->num) (n :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))
                              (((((COND :bool->(vote->bool)->(vote->bool)->vote->bool)
                                  ((((=) :num->num->bool) (i :num))
                                   ((((+) :num->num->num) (n :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 (((=) :vote->vote->bool) (A :vote)))
                                (((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num)))) (A :vote))))
                            (i :num))))))))
                     ((((+) :num->num->num) (a :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  ((((+) :num->num->num) (n :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))))
                               (((((COND :bool->(vote->bool)->(vote->bool)->vote->bool)
                                   ((((=) :num->num->bool) (i :num))
                                    ((((+) :num->num->num) (n :num))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  (((=) :vote->vote->bool) (A :vote)))
                                 (((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))))
                                (B :vote)))) (i :num))))))))
                      ((((+) :num->num->num) (b :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    (((!) :(num->bool)->bool)
                     (\(m :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((<=) :num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (m :num)))
                         ((((<=) :num->num->bool) (m :num))
                          ((((+) :num->num->num) (n :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))))
                       ((((>) :num->num->bool)
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 (((((COND :bool->(vote->bool)->(vote->bool)->vote->bool)
                                     ((((=) :num->num->bool) (i :num))
                                      ((((+) :num->num->num) (n :num))
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num))))))
                                    (((=) :vote->vote->bool) (A :vote)))
                                   (((=) :vote->vote->bool)
                                    ((f :num->vote) (i :num))))
                                  (A :vote)))) (i :num))))))))
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                (((((COND :bool->(vote->bool)->(vote->bool)->vote->bool)
                                    ((((=) :num->num->bool) (i :num))
                                     ((((+) :num->num->num) (n :num))
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))
                                   (((=) :vote->vote->bool) (A :vote)))
                                  (((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num))))
                                 (B :vote)))) (i :num)))))))))))))))
                (f :num->vote))))))))
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                ((((+) :num->num->num) (n :num))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))
                             (((((COND :bool->(vote->bool)->(vote->bool)->vote->bool)
                                 ((((=) :num->num->bool) (i :num))
                                  ((((+) :num->num->num) (n :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))
                                (((=) :vote->vote->bool) (B :vote)))
                               (((=) :vote->vote->bool)
                                ((f :num->vote) (i :num)))) (A :vote))))
                           (i :num))))))))
                    ((((+) :num->num->num) (a :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 ((((+) :num->num->num) (n :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))
                              (((((COND :bool->(vote->bool)->(vote->bool)->vote->bool)
                                  ((((=) :num->num->bool) (i :num))
                                   ((((+) :num->num->num) (n :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 (((=) :vote->vote->bool) (B :vote)))
                                (((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num)))) (B :vote))))
                            (i :num))))))))
                     ((((+) :num->num->num) (b :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   (((!) :(num->bool)->bool)
                    (\(m :num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((<=) :num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (m :num)))
                        ((((<=) :num->num->bool) (m :num))
                         ((((+) :num->num->num) (n :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      ((((>) :num->num->bool)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                (((((COND :bool->(vote->bool)->(vote->bool)->vote->bool)
                                    ((((=) :num->num->bool) (i :num))
                                     ((((+) :num->num->num) (n :num))
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))
                                   (((=) :vote->vote->bool) (B :vote)))
                                  (((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num))))
                                 (A :vote)))) (i :num))))))))
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               (((((COND :bool->(vote->bool)->(vote->bool)->vote->bool)
                                   ((((=) :num->num->bool) (i :num))
                                    ((((+) :num->num->num) (n :num))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  (((=) :vote->vote->bool) (B :vote)))
                                 (((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))))
                                (B :vote)))) (i :num)))))))))))))))
               (f :num->vote)))))))))
       ((((+) :num->num->num)
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (A :vote))))
                           (i :num)))))))) (a :num)))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num))))))))
                     ((((+) :num->num->num) (b :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   (((!) :(num->bool)->bool)
                    (\(m :num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((<=) :num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (m :num)))
                        ((((<=) :num->num->bool) (m :num)) (n :num))))
                      ((((>) :num->num->bool)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (A :vote))))
                              (i :num))))))))
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote))))
                             (i :num))))))))))))))) (f :num->vote))))))))
        ((CARD :((num->vote)->bool)->num)
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num)))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (n :num))))
                            ((((=) :vote->vote->bool)
                              ((f :num->vote) (i :num))) (A :vote))))
                          (i :num))))))))
                   ((((+) :num->num->num) (a :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (B :vote))))
                           (i :num)))))))) (b :num)))
                  (((!) :(num->bool)->bool)
                   (\(m :num).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((<=) :num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (m :num)))
                       ((((<=) :num->num->bool) (m :num)) (n :num))))
                     ((((>) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (A :vote))))
                             (i :num))))))))
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (m :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num))))))))))))))) (f :num->vote))))))))) [12]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [COND_RATOR]),3,5,11;
      ((((=) :num->num->bool)
        ((((+) :num->num->num)
          ((CARD :((num->vote)->bool)->num)
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num)))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 ((((+) :num->num->num) (n :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))
                              ((((=) :vote->vote->bool)
                                ((((COND :bool->vote->vote->vote)
                                   ((((=) :num->num->bool) (i :num))
                                    ((((+) :num->num->num) (n :num))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  (A :vote)) ((f :num->vote) (i :num))))
                               (A :vote)))) (i :num))))))))
                     ((((+) :num->num->num) (a :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  ((((+) :num->num->num) (n :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))))
                               ((((=) :vote->vote->bool)
                                 ((((COND :bool->vote->vote->vote)
                                    ((((=) :num->num->bool) (i :num))
                                     ((((+) :num->num->num) (n :num))
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))
                                   (A :vote))
                                  ((f :num->vote) (i :num))))
                                (B :vote)))) (i :num))))))))
                      ((((+) :num->num->num) (b :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    (((!) :(num->bool)->bool)
                     (\(m :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((<=) :num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (m :num)))
                         ((((<=) :num->num->bool) (m :num))
                          ((((+) :num->num->num) (n :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))))
                       ((((>) :num->num->bool)
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((=) :vote->vote->bool)
                                   ((((COND :bool->vote->vote->vote)
                                      ((((=) :num->num->bool) (i :num))
                                       ((((+) :num->num->num) (n :num))
                                        ((NUMERAL :num->num)
                                         ((BIT1 :num->num) (_0 :num))))))
                                     (A :vote))
                                    ((f :num->vote) (i :num))))
                                  (A :vote)))) (i :num))))))))
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((=) :vote->vote->bool)
                                  ((((COND :bool->vote->vote->vote)
                                     ((((=) :num->num->bool) (i :num))
                                      ((((+) :num->num->num) (n :num))
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num))))))
                                    (A :vote))
                                   ((f :num->vote) (i :num))))
                                 (B :vote)))) (i :num)))))))))))))))
                (f :num->vote))))))))
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                ((((+) :num->num->num) (n :num))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))
                             ((((=) :vote->vote->bool)
                               ((((COND :bool->vote->vote->vote)
                                  ((((=) :num->num->bool) (i :num))
                                   ((((+) :num->num->num) (n :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 (B :vote)) ((f :num->vote) (i :num))))
                              (A :vote)))) (i :num))))))))
                    ((((+) :num->num->num) (a :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 ((((+) :num->num->num) (n :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))
                              ((((=) :vote->vote->bool)
                                ((((COND :bool->vote->vote->vote)
                                   ((((=) :num->num->bool) (i :num))
                                    ((((+) :num->num->num) (n :num))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  (B :vote)) ((f :num->vote) (i :num))))
                               (B :vote)))) (i :num))))))))
                     ((((+) :num->num->num) (b :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   (((!) :(num->bool)->bool)
                    (\(m :num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((<=) :num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (m :num)))
                        ((((<=) :num->num->bool) (m :num))
                         ((((+) :num->num->num) (n :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      ((((>) :num->num->bool)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((=) :vote->vote->bool)
                                  ((((COND :bool->vote->vote->vote)
                                     ((((=) :num->num->bool) (i :num))
                                      ((((+) :num->num->num) (n :num))
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num))))))
                                    (B :vote))
                                   ((f :num->vote) (i :num))))
                                 (A :vote)))) (i :num))))))))
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((((COND :bool->vote->vote->vote)
                                    ((((=) :num->num->bool) (i :num))
                                     ((((+) :num->num->num) (n :num))
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))
                                   (B :vote))
                                  ((f :num->vote) (i :num))))
                                (B :vote)))) (i :num)))))))))))))))
               (f :num->vote)))))))))
       ((((+) :num->num->num)
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (A :vote))))
                           (i :num)))))))) (a :num)))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num))))))))
                     ((((+) :num->num->num) (b :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   (((!) :(num->bool)->bool)
                    (\(m :num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((<=) :num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (m :num)))
                        ((((<=) :num->num->bool) (m :num)) (n :num))))
                      ((((>) :num->num->bool)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (A :vote))))
                              (i :num))))))))
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote))))
                             (i :num))))))))))))))) (f :num->vote))))))))
        ((CARD :((num->vote)->bool)->num)
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num)))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (n :num))))
                            ((((=) :vote->vote->bool)
                              ((f :num->vote) (i :num))) (A :vote))))
                          (i :num))))))))
                   ((((+) :num->num->num) (a :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (B :vote))))
                           (i :num)))))))) (b :num)))
                  (((!) :(num->bool)->bool)
                   (\(m :num).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((<=) :num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (m :num)))
                       ((((<=) :num->num->bool) (m :num)) (n :num))))
                     ((((>) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (A :vote))))
                             (i :num))))))))
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (m :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num))))))))))))))) (f :num->vote))))))))) [13]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [COND_RAND]),3,5,12;
      ((((=) :num->num->bool)
        ((((+) :num->num->num)
          ((CARD :((num->vote)->bool)->num)
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num)))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 ((((+) :num->num->num) (n :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))
                              ((((=) :vote->vote->bool)
                                ((\(i :num).
                                  ((((COND :bool->vote->vote->vote)
                                     ((((=) :num->num->bool) (i :num))
                                      ((((+) :num->num->num) (n :num))
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num))))))
                                    (A :vote))
                                   ((f :num->vote) (i :num))))
                                 (i :num))) (A :vote)))) (i :num))))))))
                     ((((+) :num->num->num) (a :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  ((((+) :num->num->num) (n :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))))
                               ((((=) :vote->vote->bool)
                                 ((\(i :num).
                                   ((((COND :bool->vote->vote->vote)
                                      ((((=) :num->num->bool) (i :num))
                                       ((((+) :num->num->num) (n :num))
                                        ((NUMERAL :num->num)
                                         ((BIT1 :num->num) (_0 :num))))))
                                     (A :vote))
                                    ((f :num->vote) (i :num))))
                                  (i :num))) (B :vote)))) (i :num))))))))
                      ((((+) :num->num->num) (b :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    (((!) :(num->bool)->bool)
                     (\(m :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((<=) :num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (m :num)))
                         ((((<=) :num->num->bool) (m :num))
                          ((((+) :num->num->num) (n :num))
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))))))
                       ((((>) :num->num->bool)
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((=) :vote->vote->bool)
                                   ((\(i :num).
                                     ((((COND :bool->vote->vote->vote)
                                        ((((=) :num->num->bool)
                                          (i :num))
                                         ((((+) :num->num->num)
                                           (n :num))
                                          ((NUMERAL :num->num)
                                           ((BIT1 :num->num) (_0 :num))))))
                                       (A :vote))
                                      ((f :num->vote) (i :num))))
                                    (i :num))) (A :vote)))) (i :num))))))))
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((=) :vote->vote->bool)
                                  ((\(i :num).
                                    ((((COND :bool->vote->vote->vote)
                                       ((((=) :num->num->bool)
                                         (i :num))
                                        ((((+) :num->num->num)
                                          (n :num))
                                         ((NUMERAL :num->num)
                                          ((BIT1 :num->num) (_0 :num))))))
                                      (A :vote))
                                     ((f :num->vote) (i :num))))
                                   (i :num))) (B :vote)))) (i :num)))))))))))))))
                (f :num->vote))))))))
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                ((((+) :num->num->num) (n :num))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))
                             ((((=) :vote->vote->bool)
                               ((\(i :num).
                                 ((((COND :bool->vote->vote->vote)
                                    ((((=) :num->num->bool) (i :num))
                                     ((((+) :num->num->num) (n :num))
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))
                                   (B :vote))
                                  ((f :num->vote) (i :num)))) (i :num)))
                              (A :vote)))) (i :num))))))))
                    ((((+) :num->num->num) (a :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 ((((+) :num->num->num) (n :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))
                              ((((=) :vote->vote->bool)
                                ((\(i :num).
                                  ((((COND :bool->vote->vote->vote)
                                     ((((=) :num->num->bool) (i :num))
                                      ((((+) :num->num->num) (n :num))
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num))))))
                                    (B :vote))
                                   ((f :num->vote) (i :num))))
                                 (i :num))) (B :vote)))) (i :num))))))))
                     ((((+) :num->num->num) (b :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   (((!) :(num->bool)->bool)
                    (\(m :num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((<=) :num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (m :num)))
                        ((((<=) :num->num->bool) (m :num))
                         ((((+) :num->num->num) (n :num))
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))))))
                      ((((>) :num->num->bool)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((=) :vote->vote->bool)
                                  ((\(i :num).
                                    ((((COND :bool->vote->vote->vote)
                                       ((((=) :num->num->bool)
                                         (i :num))
                                        ((((+) :num->num->num)
                                          (n :num))
                                         ((NUMERAL :num->num)
                                          ((BIT1 :num->num) (_0 :num))))))
                                      (B :vote))
                                     ((f :num->vote) (i :num))))
                                   (i :num))) (A :vote)))) (i :num))))))))
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((\(i :num).
                                   ((((COND :bool->vote->vote->vote)
                                      ((((=) :num->num->bool) (i :num))
                                       ((((+) :num->num->num) (n :num))
                                        ((NUMERAL :num->num)
                                         ((BIT1 :num->num) (_0 :num))))))
                                     (B :vote))
                                    ((f :num->vote) (i :num))))
                                  (i :num))) (B :vote)))) (i :num)))))))))))))))
               (f :num->vote)))))))))
       ((((+) :num->num->num)
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (A :vote))))
                           (i :num)))))))) (a :num)))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num))))))))
                     ((((+) :num->num->num) (b :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   (((!) :(num->bool)->bool)
                    (\(m :num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((<=) :num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (m :num)))
                        ((((<=) :num->num->bool) (m :num)) (n :num))))
                      ((((>) :num->num->bool)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (A :vote))))
                              (i :num))))))))
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote))))
                             (i :num))))))))))))))) (f :num->vote))))))))
        ((CARD :((num->vote)->bool)->num)
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num)))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (n :num))))
                            ((((=) :vote->vote->bool)
                              ((f :num->vote) (i :num))) (A :vote))))
                          (i :num))))))))
                   ((((+) :num->num->num) (a :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (B :vote))))
                           (i :num)))))))) (b :num)))
                  (((!) :(num->bool)->bool)
                   (\(m :num).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((<=) :num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (m :num)))
                       ((((<=) :num->num->bool) (m :num)) (n :num))))
                     ((((>) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (A :vote))))
                             (i :num))))))))
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (m :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num))))))))))))))) (f :num->vote))))))))) [14]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [])),3,5,13;
      ((((=) :num->num->bool)
        ((CARD :((num->vote)->bool)->num)
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))
                     ((((+) :num->num->num) (n :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               ((((+) :num->num->num) (n :num))
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num)))))))
                            ((((=) :vote->vote->bool)
                              ((f :num->vote) (i :num))) (A :vote))))
                          (i :num))))))))
                   ((((+) :num->num->num) (a :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                ((((+) :num->num->num) (n :num))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (B :vote))))
                           (i :num))))))))
                    ((((+) :num->num->num) (b :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  (((!) :(num->bool)->bool)
                   (\(m :num).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((<=) :num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (m :num)))
                       ((((<=) :num->num->bool) (m :num))
                        ((((+) :num->num->num) (n :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))))
                     ((((>) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (A :vote))))
                             (i :num))))))))
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (m :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num))))))))))))))) (f :num->vote))))))))
       ((((+) :num->num->num)
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (A :vote))))
                           (i :num)))))))) (a :num)))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num))))))))
                     ((((+) :num->num->num) (b :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   (((!) :(num->bool)->bool)
                    (\(m :num).
                     ((((==>) :bool->bool->bool)
                       ((((/\) :bool->bool->bool)
                         ((((<=) :num->num->bool)
                           ((NUMERAL :num->num)
                            ((BIT1 :num->num) (_0 :num)))) (m :num)))
                        ((((<=) :num->num->bool) (m :num)) (n :num))))
                      ((((>) :num->num->bool)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (A :vote))))
                              (i :num))))))))
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote))))
                             (i :num))))))))))))))) (f :num->vote))))))))
        ((CARD :((num->vote)->bool)->num)
         ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
          (\(v :num->vote).
           (((?) :((num->vote)->bool)->bool)
            (\(f :num->vote).
             ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                (v :num->vote))
               ((((/\) :bool->bool->bool)
                 ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                   (f :num->vote))
                  ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                    ((((..) :num->num->num->bool)
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num)))) (n :num)))
                   ((((INSERT) :vote->(vote->bool)->vote->bool)
                     (A :vote))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (B :vote)) (EMPTY :vote->bool))))))
                ((((/\) :bool->bool->bool)
                  ((((=) :num->num->bool)
                    ((CARD :(num->bool)->num)
                     ((GSPEC :(num->bool)->num->bool)
                      (\(v :num).
                       (((?) :(num->bool)->bool)
                        (\(i :num).
                         ((((SETSPEC :num->bool->num->bool) (v :num))
                           ((((/\) :bool->bool->bool)
                             ((((IN) :num->(num->bool)->bool) (i :num))
                              ((((..) :num->num->num->bool)
                                ((NUMERAL :num->num)
                                 ((BIT1 :num->num) (_0 :num))))
                               (n :num))))
                            ((((=) :vote->vote->bool)
                              ((f :num->vote) (i :num))) (A :vote))))
                          (i :num))))))))
                   ((((+) :num->num->num) (a :num))
                    ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (B :vote))))
                           (i :num)))))))) (b :num)))
                  (((!) :(num->bool)->bool)
                   (\(m :num).
                    ((((==>) :bool->bool->bool)
                      ((((/\) :bool->bool->bool)
                        ((((<=) :num->num->bool)
                          ((NUMERAL :num->num)
                           ((BIT1 :num->num) (_0 :num)))) (m :num)))
                       ((((<=) :num->num->bool) (m :num)) (n :num))))
                     ((((>) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (m :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (A :vote))))
                             (i :num))))))))
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (m :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num))))))))))))))) (f :num->vote))))))))) [15]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [COUNTING_LEMMA]),3,5,14;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV let_CONV)),3,5,15;
    ((((=) :num->num->bool)
      (((LET :(num->num)->num->num)
        (\(n :num).
         ((LET_END :num->num)
          ((CARD :((num->vote)->bool)->num)
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num)))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (A :vote))))
                            (i :num))))))))
                     ((((+) :num->num->num) (a :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote))))
                             (i :num))))))))
                      ((((+) :num->num->num) (b :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    (((!) :(num->bool)->bool)
                     (\(m :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((<=) :num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (m :num)))
                         ((((<=) :num->num->bool) (m :num)) (n :num))))
                       ((((>) :num->num->bool)
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (A :vote)))) (i :num))))))))
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote))))
                              (i :num))))))))))))))) (f :num->vote))))))))))
       ((((+) :num->num->num)
         ((((+) :num->num->num) (a :num))
          ((((+) :num->num->num) (b :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
     ((((+) :num->num->num)
       (((LET :(num->num)->num->num)
         (\(n :num).
          ((LET_END :num->num)
           ((CARD :((num->vote)->bool)->num)
            ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
             (\(v :num->vote).
              (((?) :((num->vote)->bool)->bool)
               (\(f :num->vote).
                ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                   (v :num->vote))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                      (f :num->vote))
                     ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (n :num)))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (A :vote))
                       ((((INSERT) :vote->(vote->bool)->vote->bool)
                         (B :vote)) (EMPTY :vote->bool))))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (A :vote))))
                             (i :num)))))))) (a :num)))
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (n :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote))))
                              (i :num))))))))
                       ((((+) :num->num->num) (b :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))))
                     (((!) :(num->bool)->bool)
                      (\(m :num).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((<=) :num->num->bool)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))) (m :num)))
                          ((((<=) :num->num->bool) (m :num)) (n :num))))
                        ((((>) :num->num->bool)
                          ((CARD :(num->bool)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(i :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :num->(num->bool)->bool)
                                     (i :num))
                                    ((((..) :num->num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))
                                     (m :num))))
                                  ((((=) :vote->vote->bool)
                                    ((f :num->vote) (i :num)))
                                   (A :vote)))) (i :num))))))))
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (B :vote)))) (i :num)))))))))))))))
                 (f :num->vote))))))))))
        ((((+) :num->num->num) (a :num))
         ((((+) :num->num->num) (b :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
      (((LET :(num->num)->num->num)
        (\(n :num).
         ((LET_END :num->num)
          ((CARD :((num->vote)->bool)->num)
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num)))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (A :vote))))
                            (i :num))))))))
                     ((((+) :num->num->num) (a :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote))))
                             (i :num)))))))) (b :num)))
                    (((!) :(num->bool)->bool)
                     (\(m :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((<=) :num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (m :num)))
                         ((((<=) :num->num->bool) (m :num)) (n :num))))
                       ((((>) :num->num->bool)
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (A :vote)))) (i :num))))))))
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote))))
                              (i :num))))))))))))))) (f :num->vote))))))))))
       ((((+) :num->num->num) (a :num))
        ((((+) :num->num->num) (b :num))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))) [16]
      by MIZ3_HOL_BRANCHES [""] 1 (ABBREV_TAC (parse_term "n = a + b + 1")),3,4;
    ((((=) :num->num->bool)
      (((LET :(num->num)->num->num)
        (\(n :num).
         ((LET_END :num->num)
          ((CARD :((num->vote)->bool)->num)
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num)))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (A :vote))))
                            (i :num))))))))
                     ((((+) :num->num->num) (a :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote))))
                             (i :num))))))))
                      ((((+) :num->num->num) (b :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    (((!) :(num->bool)->bool)
                     (\(m :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((<=) :num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (m :num)))
                         ((((<=) :num->num->bool) (m :num)) (n :num))))
                       ((((>) :num->num->bool)
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (A :vote)))) (i :num))))))))
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote))))
                              (i :num))))))))))))))) (f :num->vote))))))))))
       ((((+) :num->num->num)
         ((((+) :num->num->num) (a :num))
          ((((+) :num->num->num) (b :num))
           ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
        ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
     ((((+) :num->num->num)
       (((LET :(num->num)->num->num)
         (\(n :num).
          ((LET_END :num->num)
           ((CARD :((num->vote)->bool)->num)
            ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
             (\(v :num->vote).
              (((?) :((num->vote)->bool)->bool)
               (\(f :num->vote).
                ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                   (v :num->vote))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                      (f :num->vote))
                     ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (n :num)))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (A :vote))
                       ((((INSERT) :vote->(vote->bool)->vote->bool)
                         (B :vote)) (EMPTY :vote->bool))))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (A :vote))))
                             (i :num)))))))) (a :num)))
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (n :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote))))
                              (i :num))))))))
                       ((((+) :num->num->num) (b :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))))
                     (((!) :(num->bool)->bool)
                      (\(m :num).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((<=) :num->num->bool)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))) (m :num)))
                          ((((<=) :num->num->bool) (m :num)) (n :num))))
                        ((((>) :num->num->bool)
                          ((CARD :(num->bool)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(i :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :num->(num->bool)->bool)
                                     (i :num))
                                    ((((..) :num->num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))
                                     (m :num))))
                                  ((((=) :vote->vote->bool)
                                    ((f :num->vote) (i :num)))
                                   (A :vote)))) (i :num))))))))
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (B :vote)))) (i :num)))))))))))))))
                 (f :num->vote))))))))))
        ((((+) :num->num->num) (a :num))
         ((((+) :num->num->num) (b :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
      (((LET :(num->num)->num->num)
        (\(n :num).
         ((LET_END :num->num)
          ((CARD :((num->vote)->bool)->num)
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num)))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (A :vote))))
                            (i :num))))))))
                     ((((+) :num->num->num) (a :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote))))
                             (i :num)))))))) (b :num)))
                    (((!) :(num->bool)->bool)
                     (\(m :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((<=) :num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (m :num)))
                         ((((<=) :num->num->bool) (m :num)) (n :num))))
                       ((((>) :num->num->bool)
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (A :vote)))) (i :num))))))))
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote))))
                              (i :num))))))))))))))) (f :num->vote))))))))))
       ((((+) :num->num->num)
         ((((+) :num->num->num) (a :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
        (b :num))))) [17]
      by MIZ3_HOL_BRANCHES [""] 1 (SUBST1_TAC (ARITH_RULE (parse_term "(a + 1) + b = a + b + 1"))),3,16;
    ((((=) :num->num->bool)
      (((LET :(num->num)->num->num)
        (\(n :num).
         ((LET_END :num->num)
          ((CARD :((num->vote)->bool)->num)
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num)))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (A :vote))))
                            (i :num))))))))
                     ((((+) :num->num->num) (a :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote))))
                             (i :num))))))))
                      ((((+) :num->num->num) (b :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    (((!) :(num->bool)->bool)
                     (\(m :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((<=) :num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (m :num)))
                         ((((<=) :num->num->bool) (m :num)) (n :num))))
                       ((((>) :num->num->bool)
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (A :vote)))) (i :num))))))))
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote))))
                              (i :num))))))))))))))) (f :num->vote))))))))))
       ((((+) :num->num->num)
         ((((+) :num->num->num) (a :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
        ((((+) :num->num->num) (b :num))
         ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
     ((((+) :num->num->num)
       (((LET :(num->num)->num->num)
         (\(n :num).
          ((LET_END :num->num)
           ((CARD :((num->vote)->bool)->num)
            ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
             (\(v :num->vote).
              (((?) :((num->vote)->bool)->bool)
               (\(f :num->vote).
                ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                   (v :num->vote))
                  ((((/\) :bool->bool->bool)
                    ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                      (f :num->vote))
                     ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                       ((((..) :num->num->num->bool)
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))) (n :num)))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (A :vote))
                       ((((INSERT) :vote->(vote->bool)->vote->bool)
                         (B :vote)) (EMPTY :vote->bool))))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (A :vote))))
                             (i :num)))))))) (a :num)))
                    ((((/\) :bool->bool->bool)
                      ((((=) :num->num->bool)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (n :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote))))
                              (i :num))))))))
                       ((((+) :num->num->num) (b :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))))
                     (((!) :(num->bool)->bool)
                      (\(m :num).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((<=) :num->num->bool)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))) (m :num)))
                          ((((<=) :num->num->bool) (m :num)) (n :num))))
                        ((((>) :num->num->bool)
                          ((CARD :(num->bool)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(i :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :num->(num->bool)->bool)
                                     (i :num))
                                    ((((..) :num->num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))
                                     (m :num))))
                                  ((((=) :vote->vote->bool)
                                    ((f :num->vote) (i :num)))
                                   (A :vote)))) (i :num))))))))
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (B :vote)))) (i :num)))))))))))))))
                 (f :num->vote))))))))))
        ((((+) :num->num->num) (a :num))
         ((((+) :num->num->num) (b :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))))
      (((LET :(num->num)->num->num)
        (\(n :num).
         ((LET_END :num->num)
          ((CARD :((num->vote)->bool)->num)
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num)))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (A :vote))))
                            (i :num))))))))
                     ((((+) :num->num->num) (a :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote))))
                             (i :num)))))))) (b :num)))
                    (((!) :(num->bool)->bool)
                     (\(m :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((<=) :num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (m :num)))
                         ((((<=) :num->num->bool) (m :num)) (n :num))))
                       ((((>) :num->num->bool)
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (A :vote)))) (i :num))))))))
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote))))
                              (i :num))))))))))))))) (f :num->vote))))))))))
       ((((+) :num->num->num)
         ((((+) :num->num->num) (a :num))
          ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num)))))
        (b :num))))) [18]
      by MIZ3_HOL_BRANCHES [""] 1 (SUBST1_TAC (ARITH_RULE (parse_term "(a + 1) + (b + 1) = (a + b + 1) + 1"))),3,17;
    (valid_countings:num->num->num) ((a:num) + 1) ((b:num) + 1) =
    (valid_countings:num->num->num) (a:num) ((b:num) + 1) +
    (valid_countings:num->num->num) ((a:num) + 1) (b:num) [19]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [valid_countings]),3,18;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [GSYM NOT_LT]),3,19;
  ~((b:num) < (a:num))
  ==> (valid_countings:num->num->num) ((a:num) + 1) ((b:num) + 1) =
      (if (a:num) <= (b:num)
       then 0
       else (valid_countings:num->num->num) (a:num) ((b:num) + 1) +
            (valid_countings:num->num->num) ((a:num) + 1) (b:num)) [20]
  proof
    assume ~((b:num) < (a:num)) [21];
    !(n:num).
        (a:num) + (b:num) + 1 = (n:num)
        ==> (let (n:num) = (n:num) + 1 in
             (CARD:((num->vote)->bool)->num)
             {(f:num->vote) | (f:num->vote) IN
                              1..(n:num) --> {(A:vote), (B:vote)} /\
                              (CARD:(num->bool)->num)
                              {(i:num) | (i:num) IN 1..(n:num) /\
                                         (f:num->vote) (i:num) =
                                         (A:vote)} =
                              (a:num) + 1 /\
                              (CARD:(num->bool)->num)
                              {(i:num) | (i:num) IN 1..(n:num) /\
                                         (f:num->vote) (i:num) =
                                         (B:vote)} =
                              (b:num) + 1 /\
                              (!(m:num).
                                   1 <= (m:num) /\ (m:num) <= (n:num)
                                   ==> (CARD:(num->bool)->num)
                                       {(i:num) | (i:num) IN 1..(m:num) /\
                                                  (f:num->vote) (i:num) =
                                                  (A:vote)} >
                                       (CARD:(num->bool)->num)
                                       {(i:num) | (i:num) IN 1..(m:num) /\
                                                  (f:num->vote) (i:num) =
                                                  (B:vote)})}) =
            0 [22]
    proof
      let n be num;
      assume (a:num) + (b:num) + 1 = (n:num) [23];
      ((((=) :num->num->bool)
        ((((+) :num->num->num)
          ((CARD :((num->vote)->bool)->num)
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote)) (F :bool)) (f :num->vote))))))))
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote)) (F :bool)) (f :num->vote)))))))))
       ((NUMERAL :num->num) (_0 :num))) [24]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC
  [SET_RULE (parse_term "{x | F} = EMPTY"); CARD_CLAUSES; ADD_CLAUSES]),21,23;
      ((((=) :num->num->bool)
        ((((+) :num->num->num)
          ((CARD :((num->vote)->bool)->num)
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num)))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (A :vote))))
                            (i :num)))))))) (a :num)))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote))))
                             (i :num))))))))
                      ((((+) :num->num->num) (b :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    ((((/\) :bool->bool->bool)
                      ((((>) :num->num->bool)
                        ((((+) :num->num->num) (a :num))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       ((((+) :num->num->num) (b :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num))))))
                     (((!) :(num->bool)->bool)
                      (\(m :num).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((<=) :num->num->bool)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))) (m :num)))
                          ((((<=) :num->num->bool) (m :num)) (n :num))))
                        ((((>) :num->num->bool)
                          ((CARD :(num->bool)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(i :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :num->(num->bool)->bool)
                                     (i :num))
                                    ((((..) :num->num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))
                                     (m :num))))
                                  ((((=) :vote->vote->bool)
                                    ((f :num->vote) (i :num)))
                                   (A :vote)))) (i :num))))))))
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (B :vote)))) (i :num))))))))))))))))
                (f :num->vote))))))))
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (A :vote))))
                           (i :num))))))))
                    ((((+) :num->num->num) (a :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num)))))))) (b :num)))
                   ((((/\) :bool->bool->bool)
                     ((((>) :num->num->bool)
                       ((((+) :num->num->num) (a :num))
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))))
                      ((((+) :num->num->num) (b :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    (((!) :(num->bool)->bool)
                     (\(m :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((<=) :num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (m :num)))
                         ((((<=) :num->num->bool) (m :num)) (n :num))))
                       ((((>) :num->num->bool)
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (A :vote)))) (i :num))))))))
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote))))
                              (i :num)))))))))))))))) (f :num->vote)))))))))
       ((NUMERAL :num->num) (_0 :num))) [25]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [GT; LT_ADD_RCANCEL]),21,23,24;
      ((((=) :num->num->bool)
        ((((+) :num->num->num)
          ((CARD :((num->vote)->bool)->num)
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num)))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (A :vote))))
                            (i :num)))))))) (a :num)))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote))))
                             (i :num))))))))
                      ((((+) :num->num->num) (b :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    ((((/\) :bool->bool->bool)
                      ((((>) :num->num->bool)
                        ((((+) :num->num->num)
                          ((CARD :(num->bool)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(i :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :num->(num->bool)->bool)
                                     (i :num))
                                    ((((..) :num->num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))
                                     (n :num))))
                                  ((((=) :vote->vote->bool)
                                    ((f :num->vote) (i :num)))
                                   (A :vote)))) (i :num))))))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote))))
                             (i :num)))))))))
                     (((!) :(num->bool)->bool)
                      (\(m :num).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((<=) :num->num->bool)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))) (m :num)))
                          ((((<=) :num->num->bool) (m :num)) (n :num))))
                        ((((>) :num->num->bool)
                          ((CARD :(num->bool)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(i :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :num->(num->bool)->bool)
                                     (i :num))
                                    ((((..) :num->num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))
                                     (m :num))))
                                  ((((=) :vote->vote->bool)
                                    ((f :num->vote) (i :num)))
                                   (A :vote)))) (i :num))))))))
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (B :vote)))) (i :num))))))))))))))))
                (f :num->vote))))))))
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((=) :vote->vote->bool)
                               ((f :num->vote) (i :num))) (A :vote))))
                           (i :num))))))))
                    ((((+) :num->num->num) (a :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 (n :num))))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (B :vote))))
                            (i :num)))))))) (b :num)))
                   ((((/\) :bool->bool->bool)
                     ((((>) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (A :vote))))
                             (i :num))))))))
                      ((((+) :num->num->num)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (n :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote))))
                              (i :num))))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    (((!) :(num->bool)->bool)
                     (\(m :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((<=) :num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (m :num)))
                         ((((<=) :num->num->bool) (m :num)) (n :num))))
                       ((((>) :num->num->bool)
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (A :vote)))) (i :num))))))))
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote))))
                              (i :num)))))))))))))))) (f :num->vote)))))))))
       ((NUMERAL :num->num) (_0 :num))) [26]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC
  [MESON []
     (parse_term "x = a /\\ y = b /\\ P x y <=> x = a /\\ y = b /\\ P a b")]),21,23,25;
      ((((=) :num->num->bool)
        ((((+) :num->num->num)
          ((CARD :((num->vote)->bool)->num)
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num)))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((((+) :num->num->num)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (n :num))))
                                ((((COND :bool->bool->bool->bool)
                                   ((((=) :num->num->bool) (i :num))
                                    ((((+) :num->num->num) (n :num))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  (T :bool))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (A :vote))))) (i :num))))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))))
                     ((((+) :num->num->num) (a :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((COND :bool->bool->bool->bool)
                                  ((((=) :num->num->bool) (i :num))
                                   ((((+) :num->num->num) (n :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 (F :bool))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote)))))
                             (i :num))))))))
                      ((((+) :num->num->num) (b :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    ((((/\) :bool->bool->bool)
                      ((((>) :num->num->bool)
                        ((((+) :num->num->num)
                          ((CARD :(num->bool)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(i :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :num->(num->bool)->bool)
                                     (i :num))
                                    ((((..) :num->num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))
                                     (n :num))))
                                  ((((COND :bool->bool->bool->bool)
                                     ((((=) :num->num->bool) (i :num))
                                      ((((+) :num->num->num) (n :num))
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num))))))
                                    (T :bool))
                                   ((((=) :vote->vote->bool)
                                     ((f :num->vote) (i :num)))
                                    (A :vote))))) (i :num))))))))
                         ((NUMERAL :num->num)
                          ((BIT1 :num->num) (_0 :num)))))
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((COND :bool->bool->bool->bool)
                                  ((((=) :num->num->bool) (i :num))
                                   ((((+) :num->num->num) (n :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 (F :bool))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote)))))
                             (i :num)))))))))
                     (((!) :(num->bool)->bool)
                      (\(m :num).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((<=) :num->num->bool)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))) (m :num)))
                          ((((<=) :num->num->bool) (m :num)) (n :num))))
                        ((((>) :num->num->bool)
                          ((CARD :(num->bool)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(i :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :num->(num->bool)->bool)
                                     (i :num))
                                    ((((..) :num->num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))
                                     (m :num))))
                                  ((((COND :bool->bool->bool->bool)
                                     ((((=) :num->num->bool) (i :num))
                                      ((((+) :num->num->num) (n :num))
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num))))))
                                    (T :bool))
                                   ((((=) :vote->vote->bool)
                                     ((f :num->vote) (i :num)))
                                    (A :vote))))) (i :num))))))))
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((COND :bool->bool->bool->bool)
                                    ((((=) :num->num->bool) (i :num))
                                     ((((+) :num->num->num) (n :num))
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))
                                   (F :bool))
                                  ((((=) :vote->vote->bool)
                                    ((f :num->vote) (i :num)))
                                   (B :vote))))) (i :num))))))))))))))))
                (f :num->vote))))))))
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                (n :num))))
                             ((((COND :bool->bool->bool->bool)
                                ((((=) :num->num->bool) (i :num))
                                 ((((+) :num->num->num) (n :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))
                               (F :bool))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (A :vote)))))
                           (i :num))))))))
                    ((((+) :num->num->num) (a :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((((+) :num->num->num)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (n :num))))
                                ((((COND :bool->bool->bool->bool)
                                   ((((=) :num->num->bool) (i :num))
                                    ((((+) :num->num->num) (n :num))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  (T :bool))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (B :vote))))) (i :num))))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))))
                     ((((+) :num->num->num) (b :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((/\) :bool->bool->bool)
                     ((((>) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  (n :num))))
                               ((((COND :bool->bool->bool->bool)
                                  ((((=) :num->num->bool) (i :num))
                                   ((((+) :num->num->num) (n :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 (F :bool))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (A :vote)))))
                             (i :num))))))))
                      ((((+) :num->num->num)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (n :num))))
                                ((((COND :bool->bool->bool->bool)
                                   ((((=) :num->num->bool) (i :num))
                                    ((((+) :num->num->num) (n :num))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  (T :bool))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (B :vote))))) (i :num))))))))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    (((!) :(num->bool)->bool)
                     (\(m :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((<=) :num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (m :num)))
                         ((((<=) :num->num->bool) (m :num)) (n :num))))
                       ((((>) :num->num->bool)
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((COND :bool->bool->bool->bool)
                                    ((((=) :num->num->bool) (i :num))
                                     ((((+) :num->num->num) (n :num))
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))
                                   (F :bool))
                                  ((((=) :vote->vote->bool)
                                    ((f :num->vote) (i :num)))
                                   (A :vote))))) (i :num))))))))
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((COND :bool->bool->bool->bool)
                                   ((((=) :num->num->bool) (i :num))
                                    ((((+) :num->num->num) (n :num))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  (T :bool))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (B :vote))))) (i :num))))))))))))))))
               (f :num->vote))))))))) ((NUMERAL :num->num) (_0 :num))) [27]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (SIMP_TAC [IN_NUMSEG_RESTRICT_FALSE; LE_REFL; EQ_ADD_RCANCEL]),21,23,26;
      ((((=) :num->num->bool)
        ((((+) :num->num->num)
          ((CARD :((num->vote)->bool)->num)
           ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
            (\(v :num->vote).
             (((?) :((num->vote)->bool)->bool)
              (\(f :num->vote).
               ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                  (v :num->vote))
                 ((((/\) :bool->bool->bool)
                   ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                     (f :num->vote))
                    ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                      ((((..) :num->num->num->bool)
                        ((NUMERAL :num->num)
                         ((BIT1 :num->num) (_0 :num)))) (n :num)))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (A :vote))
                      ((((INSERT) :vote->(vote->bool)->vote->bool)
                        (B :vote)) (EMPTY :vote->bool))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 ((((+) :num->num->num) (n :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))
                              ((((COND :bool->bool->bool->bool)
                                 ((((=) :num->num->bool) (i :num))
                                  ((((+) :num->num->num) (n :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))
                                (T :bool))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (A :vote)))))
                            (i :num))))))))
                     ((((+) :num->num->num) (a :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((/\) :bool->bool->bool)
                     ((((=) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  ((((+) :num->num->num) (n :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))))
                               ((((COND :bool->bool->bool->bool)
                                  ((((=) :num->num->bool) (i :num))
                                   ((((+) :num->num->num) (n :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 (F :bool))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote)))))
                             (i :num))))))))
                      ((((+) :num->num->num) (b :num))
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num))))))
                    ((((/\) :bool->bool->bool)
                      ((((>) :num->num->bool)
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   ((((+) :num->num->num) (n :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num)))))))
                                ((((COND :bool->bool->bool->bool)
                                   ((((=) :num->num->bool) (i :num))
                                    ((((+) :num->num->num) (n :num))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  (T :bool))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (A :vote))))) (i :num))))))))
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  ((((+) :num->num->num) (n :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))))
                               ((((COND :bool->bool->bool->bool)
                                  ((((=) :num->num->bool) (i :num))
                                   ((((+) :num->num->num) (n :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 (F :bool))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (B :vote)))))
                             (i :num)))))))))
                     (((!) :(num->bool)->bool)
                      (\(m :num).
                       ((((==>) :bool->bool->bool)
                         ((((/\) :bool->bool->bool)
                           ((((<=) :num->num->bool)
                             ((NUMERAL :num->num)
                              ((BIT1 :num->num) (_0 :num)))) (m :num)))
                          ((((<=) :num->num->bool) (m :num)) (n :num))))
                        ((((>) :num->num->bool)
                          ((CARD :(num->bool)->num)
                           ((GSPEC :(num->bool)->num->bool)
                            (\(v :num).
                             (((?) :(num->bool)->bool)
                              (\(i :num).
                               ((((SETSPEC :num->bool->num->bool)
                                  (v :num))
                                 ((((/\) :bool->bool->bool)
                                   ((((IN) :num->(num->bool)->bool)
                                     (i :num))
                                    ((((..) :num->num->num->bool)
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))
                                     (m :num))))
                                  ((((COND :bool->bool->bool->bool)
                                     ((((=) :num->num->bool) (i :num))
                                      ((((+) :num->num->num) (n :num))
                                       ((NUMERAL :num->num)
                                        ((BIT1 :num->num) (_0 :num))))))
                                    (T :bool))
                                   ((((=) :vote->vote->bool)
                                     ((f :num->vote) (i :num)))
                                    (A :vote))))) (i :num))))))))
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((COND :bool->bool->bool->bool)
                                    ((((=) :num->num->bool) (i :num))
                                     ((((+) :num->num->num) (n :num))
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))
                                   (F :bool))
                                  ((((=) :vote->vote->bool)
                                    ((f :num->vote) (i :num)))
                                   (B :vote))))) (i :num))))))))))))))))
                (f :num->vote))))))))
         ((CARD :((num->vote)->bool)->num)
          ((GSPEC :((num->vote)->bool)->(num->vote)->bool)
           (\(v :num->vote).
            (((?) :((num->vote)->bool)->bool)
             (\(f :num->vote).
              ((((SETSPEC :(num->vote)->bool->(num->vote)->bool)
                 (v :num->vote))
                ((((/\) :bool->bool->bool)
                  ((((IN) :(num->vote)->((num->vote)->bool)->bool)
                    (f :num->vote))
                   ((((-->) :(num->bool)->(vote->bool)->(num->vote)->bool)
                     ((((..) :num->num->num->bool)
                       ((NUMERAL :num->num)
                        ((BIT1 :num->num) (_0 :num)))) (n :num)))
                    ((((INSERT) :vote->(vote->bool)->vote->bool)
                      (A :vote))
                     ((((INSERT) :vote->(vote->bool)->vote->bool)
                       (B :vote)) (EMPTY :vote->bool))))))
                 ((((/\) :bool->bool->bool)
                   ((((=) :num->num->bool)
                     ((CARD :(num->bool)->num)
                      ((GSPEC :(num->bool)->num->bool)
                       (\(v :num).
                        (((?) :(num->bool)->bool)
                         (\(i :num).
                          ((((SETSPEC :num->bool->num->bool) (v :num))
                            ((((/\) :bool->bool->bool)
                              ((((IN) :num->(num->bool)->bool)
                                (i :num))
                               ((((..) :num->num->num->bool)
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num))))
                                ((((+) :num->num->num) (n :num))
                                 ((NUMERAL :num->num)
                                  ((BIT1 :num->num) (_0 :num)))))))
                             ((((COND :bool->bool->bool->bool)
                                ((((=) :num->num->bool) (i :num))
                                 ((((+) :num->num->num) (n :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))))
                               (F :bool))
                              ((((=) :vote->vote->bool)
                                ((f :num->vote) (i :num))) (A :vote)))))
                           (i :num))))))))
                    ((((+) :num->num->num) (a :num))
                     ((NUMERAL :num->num) ((BIT1 :num->num) (_0 :num))))))
                  ((((/\) :bool->bool->bool)
                    ((((=) :num->num->bool)
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 ((((+) :num->num->num) (n :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))
                              ((((COND :bool->bool->bool->bool)
                                 ((((=) :num->num->bool) (i :num))
                                  ((((+) :num->num->num) (n :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))
                                (T :bool))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote)))))
                            (i :num))))))))
                     ((((+) :num->num->num) (b :num))
                      ((NUMERAL :num->num)
                       ((BIT1 :num->num) (_0 :num))))))
                   ((((/\) :bool->bool->bool)
                     ((((>) :num->num->bool)
                       ((CARD :(num->bool)->num)
                        ((GSPEC :(num->bool)->num->bool)
                         (\(v :num).
                          (((?) :(num->bool)->bool)
                           (\(i :num).
                            ((((SETSPEC :num->bool->num->bool)
                               (v :num))
                              ((((/\) :bool->bool->bool)
                                ((((IN) :num->(num->bool)->bool)
                                  (i :num))
                                 ((((..) :num->num->num->bool)
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))
                                  ((((+) :num->num->num) (n :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num)))))))
                               ((((COND :bool->bool->bool->bool)
                                  ((((=) :num->num->bool) (i :num))
                                   ((((+) :num->num->num) (n :num))
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))))
                                 (F :bool))
                                ((((=) :vote->vote->bool)
                                  ((f :num->vote) (i :num))) (A :vote)))))
                             (i :num))))))))
                      ((CARD :(num->bool)->num)
                       ((GSPEC :(num->bool)->num->bool)
                        (\(v :num).
                         (((?) :(num->bool)->bool)
                          (\(i :num).
                           ((((SETSPEC :num->bool->num->bool) (v :num))
                             ((((/\) :bool->bool->bool)
                               ((((IN) :num->(num->bool)->bool)
                                 (i :num))
                                ((((..) :num->num->num->bool)
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num))))
                                 ((((+) :num->num->num) (n :num))
                                  ((NUMERAL :num->num)
                                   ((BIT1 :num->num) (_0 :num)))))))
                              ((((COND :bool->bool->bool->bool)
                                 ((((=) :num->num->bool) (i :num))
                                  ((((+) :num->num->num) (n :num))
                                   ((NUMERAL :num->num)
                                    ((BIT1 :num->num) (_0 :num))))))
                                (T :bool))
                               ((((=) :vote->vote->bool)
                                 ((f :num->vote) (i :num))) (B :vote)))))
                            (i :num)))))))))
                    (((!) :(num->bool)->bool)
                     (\(m :num).
                      ((((==>) :bool->bool->bool)
                        ((((/\) :bool->bool->bool)
                          ((((<=) :num->num->bool)
                            ((NUMERAL :num->num)
                             ((BIT1 :num->num) (_0 :num)))) (m :num)))
                         ((((<=) :num->num->bool) (m :num)) (n :num))))
                       ((((>) :num->num->bool)
                         ((CARD :(num->bool)->num)
                          ((GSPEC :(num->bool)->num->bool)
                           (\(v :num).
                            (((?) :(num->bool)->bool)
                             (\(i :num).
                              ((((SETSPEC :num->bool->num->bool)
                                 (v :num))
                                ((((/\) :bool->bool->bool)
                                  ((((IN) :num->(num->bool)->bool)
                                    (i :num))
                                   ((((..) :num->num->num->bool)
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))
                                    (m :num))))
                                 ((((COND :bool->bool->bool->bool)
                                    ((((=) :num->num->bool) (i :num))
                                     ((((+) :num->num->num) (n :num))
                                      ((NUMERAL :num->num)
                                       ((BIT1 :num->num) (_0 :num))))))
                                   (F :bool))
                                  ((((=) :vote->vote->bool)
                                    ((f :num->vote) (i :num)))
                                   (A :vote))))) (i :num))))))))
                        ((CARD :(num->bool)->num)
                         ((GSPEC :(num->bool)->num->bool)
                          (\(v :num).
                           (((?) :(num->bool)->bool)
                            (\(i :num).
                             ((((SETSPEC :num->bool->num->bool)
                                (v :num))
                               ((((/\) :bool->bool->bool)
                                 ((((IN) :num->(num->bool)->bool)
                                   (i :num))
                                  ((((..) :num->num->num->bool)
                                    ((NUMERAL :num->num)
                                     ((BIT1 :num->num) (_0 :num))))
                                   (m :num))))
                                ((((COND :bool->bool->bool->bool)
                                   ((((=) :num->num->bool) (i :num))
                                    ((((+) :num->num->num) (n :num))
                                     ((NUMERAL :num->num)
                                      ((BIT1 :num->num) (_0 :num))))))
                                  (T :bool))
                                 ((((=) :vote->vote->bool)
                                   ((f :num->vote) (i :num)))
                                  (B :vote))))) (i :num))))))))))))))))
               (f :num->vote))))))))) ((NUMERAL :num->num) (_0 :num))) [28]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [CARD_NUMSEG_RESTRICT_SUC]),21,23,27;
      (CARD:((num->vote)->bool)->num)
      {(f:num->vote) | (f:num->vote) IN
                       1..(n:num) --> {(A:vote), (B:vote)} /\
                       (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                  (if (i:num) = (n:num) + 1
                                   then (T:bool)
                                   else (f:num->vote) (i:num) =
                                        (A:vote))} =
                       (a:num) + 1 /\
                       (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                  (if (i:num) = (n:num) + 1
                                   then (F:bool)
                                   else (f:num->vote) (i:num) =
                                        (B:vote))} =
                       (b:num) + 1 /\
                       (!(m:num).
                            1 <= (m:num) /\ (m:num) <= (n:num) + 1
                            ==> (CARD:(num->bool)->num)
                                {(i:num) | (i:num) IN 1..(m:num) /\
                                           (if (i:num) = (n:num) + 1
                                            then (T:bool)
                                            else (f:num->vote) (i:num) =
                                                 (A:vote))} >
                                (CARD:(num->bool)->num)
                                {(i:num) | (i:num) IN 1..(m:num) /\
                                           (if (i:num) = (n:num) + 1
                                            then (F:bool)
                                            else (f:num->vote) (i:num) =
                                                 (B:vote))})} +
      (CARD:((num->vote)->bool)->num)
      {(f:num->vote) | (f:num->vote) IN
                       1..(n:num) --> {(A:vote), (B:vote)} /\
                       (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                  (if (i:num) = (n:num) + 1
                                   then (F:bool)
                                   else (f:num->vote) (i:num) =
                                        (A:vote))} =
                       (a:num) + 1 /\
                       (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                  (if (i:num) = (n:num) + 1
                                   then (T:bool)
                                   else (f:num->vote) (i:num) =
                                        (B:vote))} =
                       (b:num) + 1 /\
                       (!(m:num).
                            1 <= (m:num) /\ (m:num) <= (n:num) + 1
                            ==> (CARD:(num->bool)->num)
                                {(i:num) | (i:num) IN 1..(m:num) /\
                                           (if (i:num) = (n:num) + 1
                                            then (F:bool)
                                            else (f:num->vote) (i:num) =
                                                 (A:vote))} >
                                (CARD:(num->bool)->num)
                                {(i:num) | (i:num) IN 1..(m:num) /\
                                           (if (i:num) = (n:num) + 1
                                            then (T:bool)
                                            else (f:num->vote) (i:num) =
                                                 (B:vote))})} =
      0 [29]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [FORALL_RANGE_SUC]),21,23,28;
      (CARD:((num->vote)->bool)->num)
      {(f:num->vote) | (f:num->vote) IN
                       1..(n:num) --> {(A:vote), (B:vote)} /\
                       (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                  (if (i:num) = (n:num) + 1
                                   then (A:vote) = (A:vote)
                                   else (f:num->vote) (i:num) =
                                        (A:vote))} =
                       (a:num) + 1 /\
                       (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                  (if (i:num) = (n:num) + 1
                                   then (A:vote) = (B:vote)
                                   else (f:num->vote) (i:num) =
                                        (B:vote))} =
                       (b:num) + 1 /\
                       (!(m:num).
                            1 <= (m:num) /\ (m:num) <= (n:num) + 1
                            ==> (CARD:(num->bool)->num)
                                {(i:num) | (i:num) IN 1..(m:num) /\
                                           (if (i:num) = (n:num) + 1
                                            then (A:vote) = (A:vote)
                                            else (f:num->vote) (i:num) =
                                                 (A:vote))} >
                                (CARD:(num->bool)->num)
                                {(i:num) | (i:num) IN 1..(m:num) /\
                                           (if (i:num) = (n:num) + 1
                                            then (A:vote) = (B:vote)
                                            else (f:num->vote) (i:num) =
                                                 (B:vote))})} +
      (CARD:((num->vote)->bool)->num)
      {(f:num->vote) | (f:num->vote) IN
                       1..(n:num) --> {(A:vote), (B:vote)} /\
                       (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                  (if (i:num) = (n:num) + 1
                                   then (B:vote) = (A:vote)
                                   else (f:num->vote) (i:num) =
                                        (A:vote))} =
                       (a:num) + 1 /\
                       (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                  (if (i:num) = (n:num) + 1
                                   then (B:vote) = (B:vote)
                                   else (f:num->vote) (i:num) =
                                        (B:vote))} =
                       (b:num) + 1 /\
                       (!(m:num).
                            1 <= (m:num) /\ (m:num) <= (n:num) + 1
                            ==> (CARD:(num->bool)->num)
                                {(i:num) | (i:num) IN 1..(m:num) /\
                                           (if (i:num) = (n:num) + 1
                                            then (B:vote) = (A:vote)
                                            else (f:num->vote) (i:num) =
                                                 (A:vote))} >
                                (CARD:(num->bool)->num)
                                {(i:num) | (i:num) IN 1..(m:num) /\
                                           (if (i:num) = (n:num) + 1
                                            then (B:vote) = (B:vote)
                                            else (f:num->vote) (i:num) =
                                                 (B:vote))})} =
      0 [30]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [vote_DISTINCT]),21,23,29;
      (CARD:((num->vote)->bool)->num)
      {(f:num->vote) | (f:num->vote) IN
                       1..(n:num) --> {(A:vote), (B:vote)} /\
                       (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                  (if (i:num) = (n:num) + 1
                                   then ((=):vote->vote->bool) (A:vote)
                                   else ((=):vote->vote->bool)
                                        ((f:num->vote) (i:num)))
                                  (A:vote)} =
                       (a:num) + 1 /\
                       (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                  (if (i:num) = (n:num) + 1
                                   then ((=):vote->vote->bool) (A:vote)
                                   else ((=):vote->vote->bool)
                                        ((f:num->vote) (i:num)))
                                  (B:vote)} =
                       (b:num) + 1 /\
                       (!(m:num).
                            1 <= (m:num) /\ (m:num) <= (n:num) + 1
                            ==> (CARD:(num->bool)->num)
                                {(i:num) | (i:num) IN 1..(m:num) /\
                                           (if (i:num) = (n:num) + 1
                                            then ((=):vote->vote->bool)
                                                 (A:vote)
                                            else ((=):vote->vote->bool)
                                                 ((f:num->vote)
                                                 (i:num)))
                                           (A:vote)} >
                                (CARD:(num->bool)->num)
                                {(i:num) | (i:num) IN 1..(m:num) /\
                                           (if (i:num) = (n:num) + 1
                                            then ((=):vote->vote->bool)
                                                 (A:vote)
                                            else ((=):vote->vote->bool)
                                                 ((f:num->vote)
                                                 (i:num)))
                                           (B:vote)})} +
      (CARD:((num->vote)->bool)->num)
      {(f:num->vote) | (f:num->vote) IN
                       1..(n:num) --> {(A:vote), (B:vote)} /\
                       (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                  (if (i:num) = (n:num) + 1
                                   then ((=):vote->vote->bool) (B:vote)
                                   else ((=):vote->vote->bool)
                                        ((f:num->vote) (i:num)))
                                  (A:vote)} =
                       (a:num) + 1 /\
                       (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                  (if (i:num) = (n:num) + 1
                                   then ((=):vote->vote->bool) (B:vote)
                                   else ((=):vote->vote->bool)
                                        ((f:num->vote) (i:num)))
                                  (B:vote)} =
                       (b:num) + 1 /\
                       (!(m:num).
                            1 <= (m:num) /\ (m:num) <= (n:num) + 1
                            ==> (CARD:(num->bool)->num)
                                {(i:num) | (i:num) IN 1..(m:num) /\
                                           (if (i:num) = (n:num) + 1
                                            then ((=):vote->vote->bool)
                                                 (B:vote)
                                            else ((=):vote->vote->bool)
                                                 ((f:num->vote)
                                                 (i:num)))
                                           (A:vote)} >
                                (CARD:(num->bool)->num)
                                {(i:num) | (i:num) IN 1..(m:num) /\
                                           (if (i:num) = (n:num) + 1
                                            then ((=):vote->vote->bool)
                                                 (B:vote)
                                            else ((=):vote->vote->bool)
                                                 ((f:num->vote)
                                                 (i:num)))
                                           (B:vote)})} =
      0 [31]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [COND_RATOR]),21,23,30;
      (CARD:((num->vote)->bool)->num)
      {(f:num->vote) | (f:num->vote) IN
                       1..(n:num) --> {(A:vote), (B:vote)} /\
                       (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                  (if (i:num) = (n:num) + 1
                                   then (A:vote)
                                   else (f:num->vote) (i:num)) =
                                  (A:vote)} =
                       (a:num) + 1 /\
                       (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                  (if (i:num) = (n:num) + 1
                                   then (A:vote)
                                   else (f:num->vote) (i:num)) =
                                  (B:vote)} =
                       (b:num) + 1 /\
                       (!(m:num).
                            1 <= (m:num) /\ (m:num) <= (n:num) + 1
                            ==> (CARD:(num->bool)->num)
                                {(i:num) | (i:num) IN 1..(m:num) /\
                                           (if (i:num) = (n:num) + 1
                                            then (A:vote)
                                            else (f:num->vote) (i:num)) =
                                           (A:vote)} >
                                (CARD:(num->bool)->num)
                                {(i:num) | (i:num) IN 1..(m:num) /\
                                           (if (i:num) = (n:num) + 1
                                            then (A:vote)
                                            else (f:num->vote) (i:num)) =
                                           (B:vote)})} +
      (CARD:((num->vote)->bool)->num)
      {(f:num->vote) | (f:num->vote) IN
                       1..(n:num) --> {(A:vote), (B:vote)} /\
                       (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                  (if (i:num) = (n:num) + 1
                                   then (B:vote)
                                   else (f:num->vote) (i:num)) =
                                  (A:vote)} =
                       (a:num) + 1 /\
                       (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                  (if (i:num) = (n:num) + 1
                                   then (B:vote)
                                   else (f:num->vote) (i:num)) =
                                  (B:vote)} =
                       (b:num) + 1 /\
                       (!(m:num).
                            1 <= (m:num) /\ (m:num) <= (n:num) + 1
                            ==> (CARD:(num->bool)->num)
                                {(i:num) | (i:num) IN 1..(m:num) /\
                                           (if (i:num) = (n:num) + 1
                                            then (B:vote)
                                            else (f:num->vote) (i:num)) =
                                           (A:vote)} >
                                (CARD:(num->bool)->num)
                                {(i:num) | (i:num) IN 1..(m:num) /\
                                           (if (i:num) = (n:num) + 1
                                            then (B:vote)
                                            else (f:num->vote) (i:num)) =
                                           (B:vote)})} =
      0 [32]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ONCE_REWRITE_TAC [COND_RAND]),21,23,31;
      (CARD:((num->vote)->bool)->num)
      {(f:num->vote) | (f:num->vote) IN
                       1..(n:num) --> {(A:vote), (B:vote)} /\
                       (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                  (\(i:num).
                                       if (i:num) = (n:num) + 1
                                       then (A:vote)
                                       else (f:num->vote) (i:num))
                                  (i:num) =
                                  (A:vote)} =
                       (a:num) + 1 /\
                       (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                  (\(i:num).
                                       if (i:num) = (n:num) + 1
                                       then (A:vote)
                                       else (f:num->vote) (i:num))
                                  (i:num) =
                                  (B:vote)} =
                       (b:num) + 1 /\
                       (!(m:num).
                            1 <= (m:num) /\ (m:num) <= (n:num) + 1
                            ==> (CARD:(num->bool)->num)
                                {(i:num) | (i:num) IN 1..(m:num) /\
                                           (\(i:num).
                                                if (i:num) =
                                                   (n:num) + 1
                                                then (A:vote)
                                                else (f:num->vote)
                                                     (i:num))
                                           (i:num) =
                                           (A:vote)} >
                                (CARD:(num->bool)->num)
                                {(i:num) | (i:num) IN 1..(m:num) /\
                                           (\(i:num).
                                                if (i:num) =
                                                   (n:num) + 1
                                                then (A:vote)
                                                else (f:num->vote)
                                                     (i:num))
                                           (i:num) =
                                           (B:vote)})} +
      (CARD:((num->vote)->bool)->num)
      {(f:num->vote) | (f:num->vote) IN
                       1..(n:num) --> {(A:vote), (B:vote)} /\
                       (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                  (\(i:num).
                                       if (i:num) = (n:num) + 1
                                       then (B:vote)
                                       else (f:num->vote) (i:num))
                                  (i:num) =
                                  (A:vote)} =
                       (a:num) + 1 /\
                       (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                  (\(i:num).
                                       if (i:num) = (n:num) + 1
                                       then (B:vote)
                                       else (f:num->vote) (i:num))
                                  (i:num) =
                                  (B:vote)} =
                       (b:num) + 1 /\
                       (!(m:num).
                            1 <= (m:num) /\ (m:num) <= (n:num) + 1
                            ==> (CARD:(num->bool)->num)
                                {(i:num) | (i:num) IN 1..(m:num) /\
                                           (\(i:num).
                                                if (i:num) =
                                                   (n:num) + 1
                                                then (B:vote)
                                                else (f:num->vote)
                                                     (i:num))
                                           (i:num) =
                                           (A:vote)} >
                                (CARD:(num->bool)->num)
                                {(i:num) | (i:num) IN 1..(m:num) /\
                                           (\(i:num).
                                                if (i:num) =
                                                   (n:num) + 1
                                                then (B:vote)
                                                else (f:num->vote)
                                                     (i:num))
                                           (i:num) =
                                           (B:vote)})} =
      0 [33]
        by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [])),21,23,32;
      (CARD:((num->vote)->bool)->num)
      {(f:num->vote) | (f:num->vote) IN
                       1..(n:num) + 1 --> {(A:vote), (B:vote)} /\
                       (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                  (f:num->vote) (i:num) = (A:vote)} =
                       (a:num) + 1 /\
                       (CARD:(num->bool)->num)
                       {(i:num) | (i:num) IN 1..(n:num) + 1 /\
                                  (f:num->vote) (i:num) = (B:vote)} =
                       (b:num) + 1 /\
                       (!(m:num).
                            1 <= (m:num) /\ (m:num) <= (n:num) + 1
                            ==> (CARD:(num->bool)->num)
                                {(i:num) | (i:num) IN 1..(m:num) /\
                                           (f:num->vote) (i:num) =
                                           (A:vote)} >
                                (CARD:(num->bool)->num)
                                {(i:num) | (i:num) IN 1..(m:num) /\
                                           (f:num->vote) (i:num) =
                                           (B:vote)})} =
      0 [34]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (GEN_REWRITE_TAC LAND_CONV [COUNTING_LEMMA]),21,23,33;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (CONV_TAC (ONCE_DEPTH_CONV let_CONV)),21,23,34;
    (let (n:num) = ((a:num) + (b:num) + 1) + 1 in
     (CARD:((num->vote)->bool)->num)
     {(f:num->vote) | (f:num->vote) IN
                      1..(n:num) --> {(A:vote), (B:vote)} /\
                      (CARD:(num->bool)->num)
                      {(i:num) | (i:num) IN 1..(n:num) /\
                                 (f:num->vote) (i:num) = (A:vote)} =
                      (a:num) + 1 /\
                      (CARD:(num->bool)->num)
                      {(i:num) | (i:num) IN 1..(n:num) /\
                                 (f:num->vote) (i:num) = (B:vote)} =
                      (b:num) + 1 /\
                      (!(m:num).
                           1 <= (m:num) /\ (m:num) <= (n:num)
                           ==> (CARD:(num->bool)->num)
                               {(i:num) | (i:num) IN 1..(m:num) /\
                                          (f:num->vote) (i:num) =
                                          (A:vote)} >
                               (CARD:(num->bool)->num)
                               {(i:num) | (i:num) IN 1..(m:num) /\
                                          (f:num->vote) (i:num) =
                                          (B:vote)})}) =
    0 [35]
      by MIZ3_HOL_BRANCHES [""] 1 (ABBREV_TAC (parse_term "n = a + b + 1")),21,22;
    (let (n:num) = ((a:num) + 1) + (b:num) + 1 in
     (CARD:((num->vote)->bool)->num)
     {(f:num->vote) | (f:num->vote) IN
                      1..(n:num) --> {(A:vote), (B:vote)} /\
                      (CARD:(num->bool)->num)
                      {(i:num) | (i:num) IN 1..(n:num) /\
                                 (f:num->vote) (i:num) = (A:vote)} =
                      (a:num) + 1 /\
                      (CARD:(num->bool)->num)
                      {(i:num) | (i:num) IN 1..(n:num) /\
                                 (f:num->vote) (i:num) = (B:vote)} =
                      (b:num) + 1 /\
                      (!(m:num).
                           1 <= (m:num) /\ (m:num) <= (n:num)
                           ==> (CARD:(num->bool)->num)
                               {(i:num) | (i:num) IN 1..(m:num) /\
                                          (f:num->vote) (i:num) =
                                          (A:vote)} >
                               (CARD:(num->bool)->num)
                               {(i:num) | (i:num) IN 1..(m:num) /\
                                          (f:num->vote) (i:num) =
                                          (B:vote)})}) =
    0 [36]
      by MIZ3_HOL_BRANCHES [""] 1 (SUBST1_TAC (ARITH_RULE (parse_term "(a + 1) + (b + 1) = (a + b + 1) + 1"))),21,35;
    (valid_countings:num->num->num) ((a:num) + 1) ((b:num) + 1) = 0 [37]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [valid_countings]),21,36;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [GSYM NOT_LT]),21,37;
qed
  by MIZ3_HOL_BRANCHES [] 2 (ASM_CASES_TAC (parse_term "b:num < a")),2,20;
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Main result.                                                              *)
(* ------------------------------------------------------------------------- *)

let ALL_COUNTINGS = Miz3_inline.prove
 (`!a b. all_countings a b = binom(a + b,a)`,
  ("@binding:100/ballot.ml:288:4:ALL_COUNTINGS:0", {miz|!(a:num) (b:num).
    (all_countings:num->num->num) (a:num) (b:num) =
    (binom:num#num->num) ((a:num) + (b:num),(a:num)) [1]
proof
  !(b:num).
      (all_countings:num->num->num) 0 (b:num) =
      (binom:num#num->num) (0 + (b:num),0) [2]
    by REWRITE_TAC [ADD_CLAUSES; BINOM_REFL; binom; ALL_COUNTINGS_0];
  !(a:num).
      (!(b:num).
           (all_countings:num->num->num) (a:num) (b:num) =
           (binom:num#num->num) ((a:num) + (b:num),(a:num)))
      ==> (!(b:num).
               (all_countings:num->num->num) ((SUC:num->num) (a:num))
               (b:num) =
               (binom:num#num->num)
               ((SUC:num->num) (a:num) + (b:num),
                (SUC:num->num) (a:num))) [3]
  proof
    let a be num;
    assume !(b:num).
               (all_countings:num->num->num) (a:num) (b:num) =
               (binom:num#num->num) ((a:num) + (b:num),(a:num)) [4];
    1 = (binom:num#num->num) ((a:num),(SUC:num->num) (a:num)) + 1 [5] by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC
  [ARITH_RULE (parse_term "1 = a + 1 <=> a = 0");
  BINOM_EQ_0;
  ARITH_RULE (parse_term "a < SUC a")]),4;
    (all_countings:num->num->num) ((SUC:num->num) (a:num)) 0 =
    (binom:num#num->num) ((a:num) + 0,(SUC:num->num) (a:num)) +
    (binom:num#num->num) ((a:num) + 0,(a:num)) [6]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ADD_CLAUSES; BINOM_REFL; binom; ALL_COUNTINGS_0]),4,5;
    !(b:num).
        (all_countings:num->num->num) ((SUC:num->num) (a:num)) (b:num) =
        (binom:num#num->num) ((a:num) + (b:num),(SUC:num->num) (a:num)) +
        (binom:num#num->num) ((a:num) + (b:num),(a:num))
        ==> (all_countings:num->num->num) ((SUC:num->num) (a:num))
            ((SUC:num->num) (b:num)) =
            (binom:num#num->num)
            ((a:num) + (SUC:num->num) (b:num),(SUC:num->num) (a:num)) +
            (binom:num#num->num)
            ((a:num) + (SUC:num->num) (b:num),(a:num)) [7]
    proof
      let b be num;
      assume (all_countings:num->num->num) ((SUC:num->num) (a:num))
             (b:num) =
             (binom:num#num->num)
             ((a:num) + (b:num),(SUC:num->num) (a:num)) +
             (binom:num#num->num) ((a:num) + (b:num),(a:num)) [8];
      (binom:num#num->num) ((a:num) + (SUC:num->num) (b:num),(a:num)) +
      (binom:num#num->num) ((a:num) + (b:num),(SUC:num->num) (a:num)) +
      (binom:num#num->num) ((a:num) + (b:num),(a:num)) =
      ((binom:num#num->num) ((a:num) + (b:num),(SUC:num->num) (a:num)) +
       (binom:num#num->num) ((a:num) + (b:num),(a:num))) +
      (binom:num#num->num) ((SUC:num->num) ((a:num) + (b:num)),(a:num)) [9]
        by MIZ3_HOL_CONTEXT [""; ""] (REWRITE_TAC [ADD_CLAUSES; ADD_AC]),4,8;
      (all_countings:num->num->num) (a:num) ((b:num) + 1) +
      (all_countings:num->num->num) ((a:num) + 1) (b:num) =
      ((binom:num#num->num) ((a:num) + (b:num),(a:num) + 1) +
       (binom:num#num->num) ((a:num) + (b:num),(a:num))) +
      (binom:num#num->num) (((a:num) + (b:num)) + 1,(a:num)) [10]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC [binom; GSYM ADD1]),4,8,9;
      (all_countings:num->num->num) ((SUC:num->num) (a:num))
      ((SUC:num->num) (b:num)) =
      ((binom:num#num->num) ((a:num) + (b:num),(SUC:num->num) (a:num)) +
       (binom:num#num->num) ((a:num) + (b:num),(a:num))) +
      (binom:num#num->num) ((SUC:num->num) ((a:num) + (b:num)),(a:num)) [11]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ALL_COUNTINGS_SUC; ADD1]),4,8,10;
    qed
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; BINOM_REFL; binom; ALL_COUNTINGS_0]),4,8,11;
    !(b:num).
        (all_countings:num->num->num) ((SUC:num->num) (a:num)) (b:num) =
        (binom:num#num->num) ((a:num) + (b:num),(SUC:num->num) (a:num)) +
        (binom:num#num->num) ((a:num) + (b:num),(a:num)) [12]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),4,6,7;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ADD_CLAUSES; BINOM_REFL; binom; ALL_COUNTINGS_0]),4,12;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
|miz}));;

let VALID_COUNTINGS = Miz3_inline.prove
 (`!a b. (a + b) * valid_countings a b = (a - b) * binom(a + b,a)`,
  ("@binding:100/ballot.ml:300:4:VALID_COUNTINGS:0", {miz|!(a:num) (b:num).
    ((a:num) + (b:num)) *
    (valid_countings:num->num->num) (a:num) (b:num) =
    ((a:num) - (b:num)) *
    (binom:num#num->num) ((a:num) + (b:num),(a:num)) [1]
proof
  (0 + 0) * (valid_countings:num->num->num) 0 0 = 0 [2]
    by ASM_REWRITE_TAC [VALID_COUNTINGS_0; MULT_CLAUSES; ADD_CLAUSES];
  !(b:num).
      (0 + (b:num)) * (valid_countings:num->num->num) 0 (b:num) = 0
      ==> (0 + (SUC:num->num) (b:num)) *
          (valid_countings:num->num->num) 0 ((SUC:num->num) (b:num)) =
          0 [3]
  proof
    let b be num;
    assume (0 + (b:num)) * (valid_countings:num->num->num) 0 (b:num) =
           0 [4];
  qed
    by MIZ3_HOL_CONTEXT [""] (ASM_REWRITE_TAC [VALID_COUNTINGS_0; MULT_CLAUSES; ADD_CLAUSES]),4;
  !(b:num).
      (0 + (b:num)) * (valid_countings:num->num->num) 0 (b:num) = 0 [5]
    by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),2,3;
  !(b:num).
      (0 + (b:num)) * (valid_countings:num->num->num) 0 (b:num) =
      (0 - (b:num)) * (binom:num#num->num) (0 + (b:num),0) [6]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [VALID_COUNTINGS_0; SUB_0; MULT_CLAUSES]),5;
  !(a:num).
      (!(b:num).
           ((a:num) + (b:num)) *
           (valid_countings:num->num->num) (a:num) (b:num) =
           ((a:num) - (b:num)) *
           (binom:num#num->num) ((a:num) + (b:num),(a:num)))
      ==> (!(b:num).
               ((SUC:num->num) (a:num) + (b:num)) *
               (valid_countings:num->num->num) ((SUC:num->num) (a:num))
               (b:num) =
               ((SUC:num->num) (a:num) - (b:num)) *
               (binom:num#num->num)
               ((SUC:num->num) (a:num) + (b:num),
                (SUC:num->num) (a:num))) [7]
  proof
    let a be num;
    assume !(b:num).
               ((a:num) + (b:num)) *
               (valid_countings:num->num->num) (a:num) (b:num) =
               ((a:num) - (b:num)) *
               (binom:num#num->num) ((a:num) + (b:num),(a:num)) [8];
    ((SUC:num->num) (a:num) + 0) *
    (valid_countings:num->num->num) ((SUC:num->num) (a:num)) 0 =
    ((SUC:num->num) (a:num) - 0) *
    (binom:num#num->num)
    ((SUC:num->num) (a:num) + 0,(SUC:num->num) (a:num)) [9]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [VALID_COUNTINGS_0; ADD_CLAUSES; BINOM_REFL; SUB_0]),8;
    !(b:num).
        ((SUC:num->num) (a:num) + (b:num)) *
        (valid_countings:num->num->num) ((SUC:num->num) (a:num))
        (b:num) =
        ((SUC:num->num) (a:num) - (b:num)) *
        (binom:num#num->num)
        ((SUC:num->num) (a:num) + (b:num),(SUC:num->num) (a:num))
        ==> ((SUC:num->num) (a:num) + (SUC:num->num) (b:num)) *
            (valid_countings:num->num->num) ((SUC:num->num) (a:num))
            ((SUC:num->num) (b:num)) =
            ((SUC:num->num) (a:num) - (SUC:num->num) (b:num)) *
            (binom:num#num->num)
            ((SUC:num->num) (a:num) + (SUC:num->num) (b:num),
             (SUC:num->num) (a:num)) [10]
    proof
      let b be num;
      assume ((SUC:num->num) (a:num) + (b:num)) *
             (valid_countings:num->num->num) ((SUC:num->num) (a:num))
             (b:num) =
             ((SUC:num->num) (a:num) - (b:num)) *
             (binom:num#num->num)
             ((SUC:num->num) (a:num) + (b:num),(SUC:num->num) (a:num)) [11];
      (a:num) <= (b:num)
      ==> ((SUC:num->num) (a:num) + (SUC:num->num) (b:num)) * 0 =
          ((SUC:num->num) (a:num) - (SUC:num->num) (b:num)) *
          (binom:num#num->num)
          ((SUC:num->num) (a:num) + (SUC:num->num) (b:num),
           (SUC:num->num) (a:num)) [12]
      proof
        assume (a:num) <= (b:num) [13];
      qed
        by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_SIMP_TAC
  [MULT_CLAUSES; ARITH_RULE (parse_term "a <= b ==> SUC a - SUC b = 0")]),8,11,13;
      ~((a:num) <= (b:num))
      ==> ((SUC:num->num) (a:num) + (SUC:num->num) (b:num)) *
          ((valid_countings:num->num->num) (a:num)
           ((SUC:num->num) (b:num)) +
           (valid_countings:num->num->num) ((SUC:num->num) (a:num))
           (b:num)) =
          ((SUC:num->num) (a:num) - (SUC:num->num) (b:num)) *
          (binom:num#num->num)
          ((SUC:num->num) (a:num) + (SUC:num->num) (b:num),
           (SUC:num->num) (a:num)) [14]
      proof
        assume ~((a:num) <= (b:num)) [15];
        ~((real_of_num:num->real)((FACT:num->num) ((a:num) + (b:num))) =
          (real_of_num:num->real)0)
        ==> ~((real_of_num:num->real)((FACT:num->num) (b:num)) =
              (real_of_num:num->real)0)
        ==> ~((real_of_num:num->real)((FACT:num->num) (a:num)) =
              (real_of_num:num->real)0)
        ==> (real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_of_num:num->real)(b:num))
             ((real_of_num:num->real)1))
            ((real_of_num:num->real)((FACT:num->num) (b:num))))
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_add:real->real->real)
               ((real_of_num:num->real)(a:num))
              ((real_of_num:num->real)1))
             ((real_of_num:num->real)((FACT:num->num) (a:num))))
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((SUC:num->num)
                                     ((SUC:num->num)
                                     ((a:num) + (b:num))),
                                     (SUC:num->num) (a:num))))) =
            (real_mul:real->real->real)
            ((real_add:real->real->real)
             ((real_add:real->real->real)
              ((real_add:real->real->real)
               ((real_of_num:num->real)(a:num))
              ((real_of_num:num->real)(b:num)))
             ((real_of_num:num->real)1))
            ((real_of_num:num->real)1))
            ((real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_add:real->real->real)
               ((real_of_num:num->real)(a:num))
              ((real_of_num:num->real)(b:num)))
             ((real_of_num:num->real)1))
            ((real_of_num:num->real)((FACT:num->num)
                                    ((a:num) + (b:num)))))
        ==> (real_mul:real->real->real)
            ((real_of_num:num->real)((FACT:num->num) (b:num)))
            ((real_mul:real->real->real)
             ((real_mul:real->real->real)
              ((real_add:real->real->real)
               ((real_of_num:num->real)(a:num))
              ((real_of_num:num->real)1))
             ((real_of_num:num->real)((FACT:num->num) (a:num))))
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((SUC:num->num) ((a:num) + (b:num)),
                                     (SUC:num->num) (a:num))))) =
            (real_mul:real->real->real)
            ((real_add:real->real->real)
             ((real_add:real->real->real)
              ((real_of_num:num->real)(a:num))
             ((real_of_num:num->real)(b:num)))
            ((real_of_num:num->real)1))
            ((real_of_num:num->real)((FACT:num->num)
                                    ((a:num) + (b:num))))
        ==> (real_mul:real->real->real)
            ((real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_of_num:num->real)(b:num))
             ((real_of_num:num->real)1))
            ((real_of_num:num->real)((FACT:num->num) (b:num))))
            ((real_mul:real->real->real)
             ((real_of_num:num->real)((FACT:num->num) (a:num)))
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((SUC:num->num) ((a:num) + (b:num)),
                                     (a:num))))) =
            (real_mul:real->real->real)
            ((real_add:real->real->real)
             ((real_add:real->real->real)
              ((real_of_num:num->real)(a:num))
             ((real_of_num:num->real)(b:num)))
            ((real_of_num:num->real)1))
            ((real_of_num:num->real)((FACT:num->num)
                                    ((a:num) + (b:num))))
        ==> (real_mul:real->real->real)
            ((real_add:real->real->real)
             ((real_add:real->real->real)
              ((real_add:real->real->real)
               ((real_of_num:num->real)(a:num))
              ((real_of_num:num->real)(b:num)))
             ((real_of_num:num->real)1))
            ((real_of_num:num->real)1))
            ((real_add:real->real->real)
             ((real_mul:real->real->real)
              ((real_add:real->real->real)
               ((real_add:real->real->real)
                ((real_of_num:num->real)(a:num))
               ((real_of_num:num->real)(b:num)))
              ((real_of_num:num->real)1))
             ((real_mul:real->real->real)
              ((real_sub:real->real->real)
               ((real_of_num:num->real)(a:num))
              ((real_add:real->real->real)
               ((real_of_num:num->real)(b:num))
              ((real_of_num:num->real)1)))
             ((real_of_num:num->real)((binom:num#num->num)
                                     ((SUC:num->num)
                                      ((a:num) + (b:num)),
                                      (a:num))))))
            ((real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_add:real->real->real)
               ((real_of_num:num->real)(a:num))
              ((real_of_num:num->real)(b:num)))
             ((real_of_num:num->real)1))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real)
              ((real_add:real->real->real)
               ((real_of_num:num->real)(a:num))
              ((real_of_num:num->real)1))
             ((real_of_num:num->real)(b:num)))
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((SUC:num->num) ((a:num) + (b:num)),
                                     (SUC:num->num) (a:num))))))) =
            (real_mul:real->real->real)
            ((real_add:real->real->real)
             ((real_add:real->real->real)
              ((real_of_num:num->real)(a:num))
             ((real_of_num:num->real)(b:num)))
            ((real_of_num:num->real)1))
            ((real_mul:real->real->real)
             ((real_add:real->real->real)
              ((real_add:real->real->real)
               ((real_of_num:num->real)(a:num))
              ((real_of_num:num->real)(b:num)))
             ((real_of_num:num->real)1))
            ((real_mul:real->real->real)
             ((real_sub:real->real->real)
              ((real_add:real->real->real)
               ((real_of_num:num->real)(a:num))
              ((real_of_num:num->real)1))
             ((real_add:real->real->real)
              ((real_of_num:num->real)(b:num))
             ((real_of_num:num->real)1)))
            ((real_of_num:num->real)((binom:num#num->num)
                                    ((SUC:num->num)
                                     ((SUC:num->num)
                                     ((a:num) + (b:num))),
                                     (SUC:num->num) (a:num)))))) [16]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC REAL_RING),8,11,15;
        0 < (FACT:num->num) ((a:num) + (b:num))
        ==> 0 < (FACT:num->num) (b:num)
        ==> 0 < (FACT:num->num) (a:num)
        ==> ((SUC:num->num) (b:num) * (FACT:num->num) (b:num)) *
            ((SUC:num->num) (a:num) * (FACT:num->num) (a:num)) *
            (binom:num#num->num)
            ((SUC:num->num) ((SUC:num->num) ((a:num) + (b:num))),
             (SUC:num->num) (a:num)) =
            (SUC:num->num) ((SUC:num->num) ((a:num) + (b:num))) *
            (SUC:num->num) ((a:num) + (b:num)) *
            (FACT:num->num) ((a:num) + (b:num))
        ==> (FACT:num->num) (b:num) *
            ((SUC:num->num) (a:num) * (FACT:num->num) (a:num)) *
            (binom:num#num->num)
            ((SUC:num->num) ((a:num) + (b:num)),(SUC:num->num) (a:num)) =
            (SUC:num->num) ((a:num) + (b:num)) *
            (FACT:num->num) ((a:num) + (b:num))
        ==> ((SUC:num->num) (b:num) * (FACT:num->num) (b:num)) *
            (FACT:num->num) (a:num) *
            (binom:num#num->num)
            ((SUC:num->num) ((a:num) + (b:num)),(a:num)) =
            (SUC:num->num) ((a:num) + (b:num)) *
            (FACT:num->num) ((a:num) + (b:num))
        ==> (SUC:num->num) ((SUC:num->num) ((a:num) + (b:num))) *
            ((SUC:num->num) ((a:num) + (b:num)) *
             ((a:num) - (SUC:num->num) (b:num)) *
             (binom:num#num->num)
             ((SUC:num->num) ((a:num) + (b:num)),(a:num)) +
             (SUC:num->num) ((a:num) + (b:num)) *
             ((SUC:num->num) (a:num) - (b:num)) *
             (binom:num#num->num)
             ((SUC:num->num) ((a:num) + (b:num)),
              (SUC:num->num) (a:num))) =
            (SUC:num->num) ((a:num) + (b:num)) *
            (SUC:num->num) ((a:num) + (b:num)) *
            ((SUC:num->num) (a:num) - (SUC:num->num) (b:num)) *
            (binom:num#num->num)
            ((SUC:num->num) ((SUC:num->num) ((a:num) + (b:num))),
             (SUC:num->num) (a:num)) [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM REAL_OF_NUM_EQ;
  GSYM REAL_OF_NUM_MUL;
  GSYM REAL_OF_NUM_ADD;
  GSYM REAL_OF_NUM_SUC;
  GSYM REAL_OF_NUM_SUB;
  REAL_OF_NUM_LE;
  LT_NZ;
  ARITH_RULE
    (parse_term "~(a <= b) ==> b <= SUC a /\\ SUC b <= a /\\ SUC b <= SUC a")]),8,11,15,16;
        ((SUC:num->num) (b:num) * (FACT:num->num) (b:num)) *
        ((SUC:num->num) (a:num) * (FACT:num->num) (a:num)) *
        (binom:num#num->num)
        ((SUC:num->num) ((SUC:num->num) ((a:num) + (b:num))),
         (SUC:num->num) (a:num)) =
        (SUC:num->num) ((SUC:num->num) ((a:num) + (b:num))) *
        (SUC:num->num) ((a:num) + (b:num)) *
        (FACT:num->num) ((a:num) + (b:num))
        ==> (FACT:num->num) (b:num) *
            ((SUC:num->num) (a:num) * (FACT:num->num) (a:num)) *
            (binom:num#num->num)
            ((SUC:num->num) ((a:num) + (b:num)),(SUC:num->num) (a:num)) =
            (SUC:num->num) ((a:num) + (b:num)) *
            (FACT:num->num) ((a:num) + (b:num))
        ==> ((SUC:num->num) (b:num) * (FACT:num->num) (b:num)) *
            (FACT:num->num) (a:num) *
            (binom:num#num->num)
            ((SUC:num->num) ((a:num) + (b:num)),(a:num)) =
            (SUC:num->num) ((a:num) + (b:num)) *
            (FACT:num->num) ((a:num) + (b:num))
        ==> (SUC:num->num) ((SUC:num->num) ((a:num) + (b:num))) *
            ((SUC:num->num) ((a:num) + (b:num)) *
             ((a:num) - (SUC:num->num) (b:num)) *
             (binom:num#num->num)
             ((SUC:num->num) ((a:num) + (b:num)),(a:num)) +
             (SUC:num->num) ((a:num) + (b:num)) *
             ((SUC:num->num) (a:num) - (b:num)) *
             (binom:num#num->num)
             ((SUC:num->num) ((a:num) + (b:num)),
              (SUC:num->num) (a:num))) =
            (SUC:num->num) ((a:num) + (b:num)) *
            (SUC:num->num) ((a:num) + (b:num)) *
            ((SUC:num->num) (a:num) - (SUC:num->num) (b:num)) *
            (binom:num#num->num)
            ((SUC:num->num) ((SUC:num->num) ((a:num) + (b:num))),
             (SUC:num->num) (a:num)) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MAP_EVERY (fun t -> MP_TAC (SPEC t FACT_LT))
  [parse_term "a:num"; parse_term "b:num"; parse_term "a + b:num"]),8,11,15,17;
        ((SUC:num->num) (b:num) * (FACT:num->num) (b:num)) *
        ((SUC:num->num) (a:num) * (FACT:num->num) (a:num)) *
        (binom:num#num->num)
        ((SUC:num->num) ((SUC:num->num) ((b:num) + (a:num))),
         (SUC:num->num) (a:num)) =
        (SUC:num->num) ((SUC:num->num) ((b:num) + (a:num))) *
        (SUC:num->num) ((b:num) + (a:num)) *
        (FACT:num->num) ((b:num) + (a:num))
        ==> (FACT:num->num) (b:num) *
            ((SUC:num->num) (a:num) * (FACT:num->num) (a:num)) *
            (binom:num#num->num)
            ((SUC:num->num) ((b:num) + (a:num)),(SUC:num->num) (a:num)) =
            (SUC:num->num) ((b:num) + (a:num)) *
            (FACT:num->num) ((b:num) + (a:num))
        ==> ((SUC:num->num) (b:num) * (FACT:num->num) (b:num)) *
            (FACT:num->num) (a:num) *
            (binom:num#num->num)
            ((SUC:num->num) ((b:num) + (a:num)),(a:num)) =
            (SUC:num->num) ((b:num) + (a:num)) *
            (FACT:num->num) ((b:num) + (a:num))
        ==> (SUC:num->num) ((SUC:num->num) ((a:num) + (b:num))) *
            ((SUC:num->num) ((a:num) + (b:num)) *
             ((a:num) - (SUC:num->num) (b:num)) *
             (binom:num#num->num)
             ((SUC:num->num) ((a:num) + (b:num)),(a:num)) +
             (SUC:num->num) ((a:num) + (b:num)) *
             ((SUC:num->num) (a:num) - (b:num)) *
             (binom:num#num->num)
             ((SUC:num->num) ((a:num) + (b:num)),
              (SUC:num->num) (a:num))) =
            (SUC:num->num) ((a:num) + (b:num)) *
            (SUC:num->num) ((a:num) + (b:num)) *
            ((SUC:num->num) (a:num) - (SUC:num->num) (b:num)) *
            (binom:num#num->num)
            ((SUC:num->num) ((SUC:num->num) ((a:num) + (b:num))),
             (SUC:num->num) (a:num)) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (SUBST1_TAC (ARITH_RULE (parse_term "b + a:num = a + b"))),8,11,15,18;
        (FACT:num->num) ((SUC:num->num) (b:num)) *
        (FACT:num->num) ((SUC:num->num) (a:num)) *
        (binom:num#num->num)
        ((SUC:num->num) (b:num) + (SUC:num->num) (a:num),
         (SUC:num->num) (a:num)) =
        (FACT:num->num)
        ((SUC:num->num) (b:num) + (SUC:num->num) (a:num))
        ==> (FACT:num->num) (b:num) *
            (FACT:num->num) ((SUC:num->num) (a:num)) *
            (binom:num#num->num)
            ((b:num) + (SUC:num->num) (a:num),(SUC:num->num) (a:num)) =
            (FACT:num->num) ((b:num) + (SUC:num->num) (a:num))
        ==> (FACT:num->num) ((SUC:num->num) (b:num)) *
            (FACT:num->num) (a:num) *
            (binom:num#num->num)
            ((SUC:num->num) (b:num) + (a:num),(a:num)) =
            (FACT:num->num) ((SUC:num->num) (b:num) + (a:num))
        ==> ((SUC:num->num) (a:num) + (SUC:num->num) (b:num)) *
            (((SUC:num->num) (a:num) + (b:num)) *
             ((a:num) - (SUC:num->num) (b:num)) *
             (binom:num#num->num)
             ((a:num) + (SUC:num->num) (b:num),(a:num)) +
             ((a:num) + (SUC:num->num) (b:num)) *
             ((SUC:num->num) (a:num) - (b:num)) *
             (binom:num#num->num)
             ((SUC:num->num) (a:num) + (b:num),(SUC:num->num) (a:num))) =
            ((SUC:num->num) (a:num) + (b:num)) *
            ((a:num) + (SUC:num->num) (b:num)) *
            ((SUC:num->num) (a:num) - (SUC:num->num) (b:num)) *
            (binom:num#num->num)
            ((SUC:num->num) (a:num) + (SUC:num->num) (b:num),
             (SUC:num->num) (a:num)) [20]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [ADD_CLAUSES; FACT]),8,11,15,19;
        (FACT:num->num) (b:num) *
        (FACT:num->num) ((SUC:num->num) (a:num)) *
        (binom:num#num->num)
        ((b:num) + (SUC:num->num) (a:num),(SUC:num->num) (a:num)) =
        (FACT:num->num) ((b:num) + (SUC:num->num) (a:num))
        ==> (FACT:num->num) ((SUC:num->num) (b:num)) *
            (FACT:num->num) (a:num) *
            (binom:num#num->num)
            ((SUC:num->num) (b:num) + (a:num),(a:num)) =
            (FACT:num->num) ((SUC:num->num) (b:num) + (a:num))
        ==> ((SUC:num->num) (a:num) + (SUC:num->num) (b:num)) *
            (((SUC:num->num) (a:num) + (b:num)) *
             ((a:num) - (SUC:num->num) (b:num)) *
             (binom:num#num->num)
             ((a:num) + (SUC:num->num) (b:num),(a:num)) +
             ((a:num) + (SUC:num->num) (b:num)) *
             ((SUC:num->num) (a:num) - (b:num)) *
             (binom:num#num->num)
             ((SUC:num->num) (a:num) + (b:num),(SUC:num->num) (a:num))) =
            ((SUC:num->num) (a:num) + (b:num)) *
            ((a:num) + (SUC:num->num) (b:num)) *
            ((SUC:num->num) (a:num) - (SUC:num->num) (b:num)) *
            (binom:num#num->num)
            ((SUC:num->num) (a:num) + (SUC:num->num) (b:num),
             (SUC:num->num) (a:num)) [21]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPECL [parse_term "SUC b"; parse_term "SUC a"] BINOM_FACT)),8,11,15,20;
        (FACT:num->num) ((SUC:num->num) (b:num)) *
        (FACT:num->num) (a:num) *
        (binom:num#num->num) ((SUC:num->num) (b:num) + (a:num),(a:num)) =
        (FACT:num->num) ((SUC:num->num) (b:num) + (a:num))
        ==> ((SUC:num->num) (a:num) + (SUC:num->num) (b:num)) *
            (((SUC:num->num) (a:num) + (b:num)) *
             ((a:num) - (SUC:num->num) (b:num)) *
             (binom:num#num->num)
             ((a:num) + (SUC:num->num) (b:num),(a:num)) +
             ((a:num) + (SUC:num->num) (b:num)) *
             ((SUC:num->num) (a:num) - (b:num)) *
             (binom:num#num->num)
             ((SUC:num->num) (a:num) + (b:num),(SUC:num->num) (a:num))) =
            ((SUC:num->num) (a:num) + (b:num)) *
            ((a:num) + (SUC:num->num) (b:num)) *
            ((SUC:num->num) (a:num) - (SUC:num->num) (b:num)) *
            (binom:num#num->num)
            ((SUC:num->num) (a:num) + (SUC:num->num) (b:num),
             (SUC:num->num) (a:num)) [22]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPECL [parse_term "b:num"; parse_term "SUC a"] BINOM_FACT)),8,11,15,21;
        ((SUC:num->num) (a:num) + (SUC:num->num) (b:num)) *
        (((SUC:num->num) (a:num) + (b:num)) *
         ((a:num) - (SUC:num->num) (b:num)) *
         (binom:num#num->num)
         ((a:num) + (SUC:num->num) (b:num),(a:num)) +
         ((a:num) + (SUC:num->num) (b:num)) *
         ((SUC:num->num) (a:num) - (b:num)) *
         (binom:num#num->num)
         ((SUC:num->num) (a:num) + (b:num),(SUC:num->num) (a:num))) =
        ((SUC:num->num) (a:num) + (b:num)) *
        ((a:num) + (SUC:num->num) (b:num)) *
        ((SUC:num->num) (a:num) - (SUC:num->num) (b:num)) *
        (binom:num#num->num)
        ((SUC:num->num) (a:num) + (SUC:num->num) (b:num),
         (SUC:num->num) (a:num)) [23]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MP_TAC (SPECL [parse_term "SUC b"; parse_term "a:num"] BINOM_FACT)),8,11,15,22;
        ~((a:num) + (b:num) + 1 = 0) /\
        ((SUC:num->num) (a:num) + (SUC:num->num) (b:num)) *
        (((SUC:num->num) (a:num) + (b:num)) *
         ((a:num) + (SUC:num->num) (b:num)) *
         (valid_countings:num->num->num) (a:num)
         ((SUC:num->num) (b:num)) +
         ((a:num) + (SUC:num->num) (b:num)) *
         ((SUC:num->num) (a:num) + (b:num)) *
         (valid_countings:num->num->num) ((SUC:num->num) (a:num))
         (b:num)) =
        ((SUC:num->num) (a:num) + (b:num)) *
        ((a:num) + (SUC:num->num) (b:num)) *
        ((SUC:num->num) (a:num) - (SUC:num->num) (b:num)) *
        (binom:num#num->num)
        ((SUC:num->num) (a:num) + (SUC:num->num) (b:num),
         (SUC:num->num) (a:num)) [24]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC [ADD_EQ_0; ARITH]),8,11,15,23;
        ((SUC:num->num) (a:num) + (SUC:num->num) (b:num)) *
        ((valid_countings:num->num->num) (a:num)
         ((SUC:num->num) (b:num)) +
         (valid_countings:num->num->num) ((SUC:num->num) (a:num))
         (b:num)) =
        ((SUC:num->num) (a:num) - (SUC:num->num) (b:num)) *
        (binom:num#num->num)
        ((SUC:num->num) (a:num) + (SUC:num->num) (b:num),
         (SUC:num->num) (a:num)) [25]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (MATCH_MP_TAC
  (NUM_RING
     (parse_term
        "~(a + b + 1 = 0) /\\\n    (SUC a + SUC b) *\n    ((SUC a + b) * (a + SUC b) * y + (a + SUC b) * (SUC a + b) * z) =\n    (SUC a + b) * (a + SUC b) * w\n    ==> (SUC a + SUC b) * (y + z) = w"))),8,11,15,24;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [MULT_CLAUSES; ARITH_RULE (parse_term "a <= b ==> SUC a - SUC b = 0")]),8,11,15,25;
      ((SUC:num->num) (a:num) + (SUC:num->num) (b:num)) *
      (if (a:num) <= (b:num)
       then 0
       else (valid_countings:num->num->num) (a:num)
            ((SUC:num->num) (b:num)) +
            (valid_countings:num->num->num) ((SUC:num->num) (a:num))
            (b:num)) =
      ((SUC:num->num) (a:num) - (SUC:num->num) (b:num)) *
      (binom:num#num->num)
      ((SUC:num->num) (a:num) + (SUC:num->num) (b:num),
       (SUC:num->num) (a:num)) [26]
        by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),8,11,12,14;
      (((a:num) + 1) + (b:num) + 1) *
      (if (a:num) <= (b:num)
       then 0
       else (valid_countings:num->num->num) (a:num) ((b:num) + 1) +
            (valid_countings:num->num->num) ((a:num) + 1) (b:num)) =
      (((a:num) + 1) - ((b:num) + 1)) *
      (binom:num#num->num) (((a:num) + 1) + (b:num) + 1,(a:num) + 1) [27]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM ADD1]),8,11,26;
      ((SUC:num->num) (a:num) + (SUC:num->num) (b:num)) *
      (valid_countings:num->num->num) ((SUC:num->num) (a:num))
      ((SUC:num->num) (b:num)) =
      ((SUC:num->num) (a:num) - (SUC:num->num) (b:num)) *
      (binom:num#num->num)
      ((SUC:num->num) (a:num) + (SUC:num->num) (b:num),
       (SUC:num->num) (a:num)) [28]
        by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ADD1; VALID_COUNTINGS_SUC]),8,11,27;
    qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ALL_TAC),8,11,28;
    !(b:num).
        ((SUC:num->num) (a:num) + (b:num)) *
        (valid_countings:num->num->num) ((SUC:num->num) (a:num))
        (b:num) =
        ((SUC:num->num) (a:num) - (b:num)) *
        (binom:num#num->num)
        ((SUC:num->num) (a:num) + (b:num),(SUC:num->num) (a:num)) [29]
      by MIZ3_HOL_BRANCHES [""] 2 (INDUCT_TAC),8,9,10;
  qed by MIZ3_HOL_BRANCHES [""] 1 (ALL_TAC),8,29;
qed by MIZ3_HOL_BRANCHES [] 2 (INDUCT_TAC),6,7;
|miz}));;

let BALLOT = Miz3_inline.prove
 (`!a b. &(valid_countings a b) =
            if a <= b then if b = 0 then &1 else &0
            else (&a - &b) / (&a + &b) *  &(all_countings a b)`,
  ("@binding:100/ballot.ml:331:4:BALLOT:0", {miz|!(a:num) (b:num).
    (real_of_num:num->real)((valid_countings:num->num->num) (a:num)
                           (b:num)) =
    (if (a:num) <= (b:num)
     then if (b:num) = 0
          then (real_of_num:num->real)1
          else (real_of_num:num->real)0
     else (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_sub:real->real->real)
            ((real_of_num:num->real)(a:num))
           ((real_of_num:num->real)(b:num)))
          ((real_add:real->real->real) ((real_of_num:num->real)(a:num))
          ((real_of_num:num->real)(b:num))))
          ((real_of_num:num->real)((all_countings:num->num->num)
                                   (a:num)
                                  (b:num)))) [1]
proof
  (real_of_num:num->real)1 =
  (if 0 <= 0
   then (real_of_num:num->real)1
   else (real_mul:real->real->real)
        ((real_div:real->real->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)0)
         ((real_of_num:num->real)0))
        ((real_add:real->real->real) ((real_of_num:num->real)0)
        ((real_of_num:num->real)0)))
        ((real_of_num:num->real)1)) [2]
    by REWRITE_TAC [LE_REFL; REAL_MUL_LID; LE_0; NOT_SUC; CONJUNCT1 LE];
  (real_of_num:num->real)((valid_countings:num->num->num) 0 0) =
  (if 0 <= 0
   then if 0 = 0
        then (real_of_num:num->real)1
        else (real_of_num:num->real)0
   else (real_mul:real->real->real)
        ((real_div:real->real->real)
         ((real_sub:real->real->real) ((real_of_num:num->real)0)
         ((real_of_num:num->real)0))
        ((real_add:real->real->real) ((real_of_num:num->real)0)
        ((real_of_num:num->real)0)))
        ((real_of_num:num->real)((all_countings:num->num->num) 0 0))) [3]
    by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [ALL_COUNTINGS_0; VALID_COUNTINGS_0]),2;
  !(b:num).
      (real_of_num:num->real)((valid_countings:num->num->num) 0
                             (b:num)) =
      (if 0 <= (b:num)
       then if (b:num) = 0
            then (real_of_num:num->real)1
            else (real_of_num:num->real)0
       else (real_mul:real->real->real)
            ((real_div:real->real->real)
             ((real_sub:real->real->real) ((real_of_num:num->real)0)
             ((real_of_num:num->real)(b:num)))
            ((real_add:real->real->real) ((real_of_num:num->real)0)
            ((real_of_num:num->real)(b:num))))
            ((real_of_num:num->real)((all_countings:num->num->num) 0
                                    (b:num))))
      ==> (real_of_num:num->real)((valid_countings:num->num->num) 0
                                 ((SUC:num->num) (b:num))) =
          (if 0 <= (SUC:num->num) (b:num)
           then if (SUC:num->num) (b:num) = 0
                then (real_of_num:num->real)1
                else (real_of_num:num->real)0
           else (real_mul:real->real->real)
                ((real_div:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)0)
                 ((real_of_num:num->real)((SUC:num->num) (b:num))))
                ((real_add:real->real->real) ((real_of_num:num->real)0)
                ((real_of_num:num->real)((SUC:num->num) (b:num)))))
                ((real_of_num:num->real)((all_countings:num->num->num)
                                         0
                                        ((SUC:num->num) (b:num))))) [4]
  proof
    let b be num;
    assume (real_of_num:num->real)((valid_countings:num->num->num) 0
                                  (b:num)) =
           (if 0 <= (b:num)
            then if (b:num) = 0
                 then (real_of_num:num->real)1
                 else (real_of_num:num->real)0
            else (real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)0)
                  ((real_of_num:num->real)(b:num)))
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)0)
                 ((real_of_num:num->real)(b:num))))
                 ((real_of_num:num->real)((all_countings:num->num->num)
                                          0
                                         (b:num)))) [5];
    (real_of_num:num->real)0 =
    (if 0 <= (SUC:num->num) (b:num)
     then if (SUC:num->num) (b:num) = 0
          then (real_of_num:num->real)1
          else (real_of_num:num->real)0
     else (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_sub:real->real->real) ((real_of_num:num->real)0)
           ((real_of_num:num->real)((SUC:num->num) (b:num))))
          ((real_add:real->real->real) ((real_of_num:num->real)0)
          ((real_of_num:num->real)((SUC:num->num) (b:num)))))
          ((real_of_num:num->real)1)) [6]
      by MIZ3_HOL_CONTEXT [""] (REWRITE_TAC [LE_REFL; REAL_MUL_LID; LE_0; NOT_SUC; CONJUNCT1 LE]),5;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL_COUNTINGS_0; VALID_COUNTINGS_0]),5,6;
  !(a:num).
      (!(b:num).
           (real_of_num:num->real)((valid_countings:num->num->num)
                                   (a:num)
                                  (b:num)) =
           (if (a:num) <= (b:num)
            then if (b:num) = 0
                 then (real_of_num:num->real)1
                 else (real_of_num:num->real)0
            else (real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)(a:num))
                  ((real_of_num:num->real)(b:num)))
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)(a:num))
                 ((real_of_num:num->real)(b:num))))
                 ((real_of_num:num->real)((all_countings:num->num->num)
                                          (a:num)
                                         (b:num)))))
      ==> (real_of_num:num->real)((valid_countings:num->num->num)
                                  ((SUC:num->num) (a:num))
                                 0) =
          (if (SUC:num->num) (a:num) <= 0
           then if 0 = 0
                then (real_of_num:num->real)1
                else (real_of_num:num->real)0
           else (real_mul:real->real->real)
                ((real_div:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)((SUC:num->num) (a:num)))
                 ((real_of_num:num->real)0))
                ((real_add:real->real->real)
                 ((real_of_num:num->real)((SUC:num->num) (a:num)))
                ((real_of_num:num->real)0)))
                ((real_of_num:num->real)((all_countings:num->num->num)
                                         ((SUC:num->num) (a:num))
                                        0))) [7]
  proof
    let a be num;
    assume !(b:num).
               (real_of_num:num->real)((valid_countings:num->num->num)
                                       (a:num)
                                      (b:num)) =
               (if (a:num) <= (b:num)
                then if (b:num) = 0
                     then (real_of_num:num->real)1
                     else (real_of_num:num->real)0
                else (real_mul:real->real->real)
                     ((real_div:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)(a:num))
                      ((real_of_num:num->real)(b:num)))
                     ((real_add:real->real->real)
                      ((real_of_num:num->real)(a:num))
                     ((real_of_num:num->real)(b:num))))
                     ((real_of_num:num->real)((all_countings:num->num->num)
                                              (a:num)
                                             (b:num)))) [8];
    (real_of_num:num->real)1 =
    (real_mul:real->real->real)
    ((real_div:real->real->real)
     ((real_sub:real->real->real)
      ((real_of_num:num->real)((SUC:num->num) (a:num)))
     ((real_of_num:num->real)0))
    ((real_add:real->real->real)
     ((real_of_num:num->real)((SUC:num->num) (a:num)))
    ((real_of_num:num->real)0)))
    ((real_of_num:num->real)1) [9] by MIZ3_HOL_CONTEXT [""] (SIMP_TAC
  [REAL_ADD_RID;
  REAL_SUB_RZERO;
  REAL_DIV_REFL;
  REAL_OF_NUM_EQ;
  NOT_SUC;
  REAL_MUL_LID]),8;
    (real_of_num:num->real)1 =
    (if (SUC:num->num) (a:num) <= 0
     then (real_of_num:num->real)1
     else (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_sub:real->real->real)
            ((real_of_num:num->real)((SUC:num->num) (a:num)))
           ((real_of_num:num->real)0))
          ((real_add:real->real->real)
           ((real_of_num:num->real)((SUC:num->num) (a:num)))
          ((real_of_num:num->real)0)))
          ((real_of_num:num->real)1)) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [LE_REFL; REAL_MUL_LID; LE_0; NOT_SUC; CONJUNCT1 LE]),8,9;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [ALL_COUNTINGS_0; VALID_COUNTINGS_0]),8,10;
  !(a:num) (b:num).
      (real_of_num:num->real)((valid_countings:num->num->num)
                              ((SUC:num->num) (a:num))
                             (b:num)) =
      (if (SUC:num->num) (a:num) <= (b:num)
       then if (b:num) = 0
            then (real_of_num:num->real)1
            else (real_of_num:num->real)0
       else (real_mul:real->real->real)
            ((real_div:real->real->real)
             ((real_sub:real->real->real)
              ((real_of_num:num->real)((SUC:num->num) (a:num)))
             ((real_of_num:num->real)(b:num)))
            ((real_add:real->real->real)
             ((real_of_num:num->real)((SUC:num->num) (a:num)))
            ((real_of_num:num->real)(b:num))))
            ((real_of_num:num->real)((all_countings:num->num->num)
                                     ((SUC:num->num) (a:num))
                                    (b:num))))
      ==> (!(b:num).
               (real_of_num:num->real)((valid_countings:num->num->num)
                                       (a:num)
                                      (b:num)) =
               (if (a:num) <= (b:num)
                then if (b:num) = 0
                     then (real_of_num:num->real)1
                     else (real_of_num:num->real)0
                else (real_mul:real->real->real)
                     ((real_div:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)(a:num))
                      ((real_of_num:num->real)(b:num)))
                     ((real_add:real->real->real)
                      ((real_of_num:num->real)(a:num))
                     ((real_of_num:num->real)(b:num))))
                     ((real_of_num:num->real)((all_countings:num->num->num)
                                              (a:num)
                                             (b:num)))))
      ==> (real_of_num:num->real)((valid_countings:num->num->num)
                                  ((SUC:num->num) (a:num))
                                 ((SUC:num->num) (b:num))) =
          (if (SUC:num->num) (a:num) <= (SUC:num->num) (b:num)
           then if (SUC:num->num) (b:num) = 0
                then (real_of_num:num->real)1
                else (real_of_num:num->real)0
           else (real_mul:real->real->real)
                ((real_div:real->real->real)
                 ((real_sub:real->real->real)
                  ((real_of_num:num->real)((SUC:num->num) (a:num)))
                 ((real_of_num:num->real)((SUC:num->num) (b:num))))
                ((real_add:real->real->real)
                 ((real_of_num:num->real)((SUC:num->num) (a:num)))
                ((real_of_num:num->real)((SUC:num->num) (b:num)))))
                ((real_of_num:num->real)((all_countings:num->num->num)
                                         ((SUC:num->num) (a:num))
                                        ((SUC:num->num) (b:num))))) [11]
  proof
    let a b be num;
    assume (real_of_num:num->real)((valid_countings:num->num->num)
                                   ((SUC:num->num) (a:num))
                                  (b:num)) =
           (if (SUC:num->num) (a:num) <= (b:num)
            then if (b:num) = 0
                 then (real_of_num:num->real)1
                 else (real_of_num:num->real)0
            else (real_mul:real->real->real)
                 ((real_div:real->real->real)
                  ((real_sub:real->real->real)
                   ((real_of_num:num->real)((SUC:num->num) (a:num)))
                  ((real_of_num:num->real)(b:num)))
                 ((real_add:real->real->real)
                  ((real_of_num:num->real)((SUC:num->num) (a:num)))
                 ((real_of_num:num->real)(b:num))))
                 ((real_of_num:num->real)((all_countings:num->num->num)
                                          ((SUC:num->num) (a:num))
                                         (b:num)))) [12];
    assume !(b:num).
               (real_of_num:num->real)((valid_countings:num->num->num)
                                       (a:num)
                                      (b:num)) =
               (if (a:num) <= (b:num)
                then if (b:num) = 0
                     then (real_of_num:num->real)1
                     else (real_of_num:num->real)0
                else (real_mul:real->real->real)
                     ((real_div:real->real->real)
                      ((real_sub:real->real->real)
                       ((real_of_num:num->real)(a:num))
                      ((real_of_num:num->real)(b:num)))
                     ((real_add:real->real->real)
                      ((real_of_num:num->real)(a:num))
                     ((real_of_num:num->real)(b:num))))
                     ((real_of_num:num->real)((all_countings:num->num->num)
                                              (a:num)
                                             (b:num)))) [13];
    (a:num) <= (b:num)
    ==> ((SUC:num->num) (a:num) + (SUC:num->num) (b:num)) *
        (valid_countings:num->num->num) ((SUC:num->num) (a:num))
        ((SUC:num->num) (b:num)) =
        ((SUC:num->num) (a:num) - (SUC:num->num) (b:num)) *
        (all_countings:num->num->num) ((SUC:num->num) (a:num))
        ((SUC:num->num) (b:num))
    ==> (real_of_num:num->real)((valid_countings:num->num->num)
                                ((SUC:num->num) (a:num))
                               ((SUC:num->num) (b:num))) =
        (real_of_num:num->real)0 [14]
    proof
      assume (a:num) <= (b:num) [15];
      ((SUC:num->num) (a:num) + (SUC:num->num) (b:num)) *
      (valid_countings:num->num->num) ((SUC:num->num) (a:num))
      ((SUC:num->num) (b:num)) =
      0 *
      (all_countings:num->num->num) ((SUC:num->num) (a:num))
      ((SUC:num->num) (b:num))
      ==> (real_of_num:num->real)((valid_countings:num->num->num)
                                  ((SUC:num->num) (a:num))
                                 ((SUC:num->num) (b:num))) =
          (real_of_num:num->real)0 [16]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [MULT_EQ_0; MULT_CLAUSES; ADD_EQ_0; NOT_SUC; REAL_OF_NUM_EQ]),13,12,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "a <= b ==> (SUC a - SUC b) = 0")]),13,12,15,16;
    ~((a:num) <= (b:num))
    ==> ((SUC:num->num) (a:num) + (SUC:num->num) (b:num)) *
        (valid_countings:num->num->num) ((SUC:num->num) (a:num))
        ((SUC:num->num) (b:num)) =
        ((SUC:num->num) (a:num) - (SUC:num->num) (b:num)) *
        (all_countings:num->num->num) ((SUC:num->num) (a:num))
        ((SUC:num->num) (b:num))
    ==> (real_of_num:num->real)((valid_countings:num->num->num)
                                ((SUC:num->num) (a:num))
                               ((SUC:num->num) (b:num))) =
        (real_mul:real->real->real)
        ((real_div:real->real->real)
         ((real_sub:real->real->real)
          ((real_of_num:num->real)((SUC:num->num) (a:num)))
         ((real_of_num:num->real)((SUC:num->num) (b:num))))
        ((real_add:real->real->real)
         ((real_of_num:num->real)((SUC:num->num) (a:num)))
        ((real_of_num:num->real)((SUC:num->num) (b:num)))))
        ((real_of_num:num->real)((all_countings:num->num->num)
                                 ((SUC:num->num) (a:num))
                                ((SUC:num->num) (b:num)))) [17]
    proof
      assume ~((a:num) <= (b:num)) [18];
      (real_mul:real->real->real)
      ((real_add:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(a:num))
       ((real_of_num:num->real)1))
      ((real_add:real->real->real) ((real_of_num:num->real)(b:num))
      ((real_of_num:num->real)1)))
      ((real_of_num:num->real)((valid_countings:num->num->num)
                               ((SUC:num->num) (a:num))
                              ((SUC:num->num) (b:num)))) =
      (real_mul:real->real->real)
      ((real_sub:real->real->real)
       ((real_add:real->real->real) ((real_of_num:num->real)(a:num))
       ((real_of_num:num->real)1))
      ((real_add:real->real->real) ((real_of_num:num->real)(b:num))
      ((real_of_num:num->real)1)))
      ((real_of_num:num->real)((all_countings:num->num->num)
                               ((SUC:num->num) (a:num))
                              ((SUC:num->num) (b:num))))
      ==> (real_of_num:num->real)((valid_countings:num->num->num)
                                  ((SUC:num->num) (a:num))
                                 ((SUC:num->num) (b:num))) =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_sub:real->real->real)
            ((real_add:real->real->real)
             ((real_of_num:num->real)(a:num))
            ((real_of_num:num->real)1))
           ((real_add:real->real->real)
            ((real_of_num:num->real)(b:num))
           ((real_of_num:num->real)1)))
          ((real_add:real->real->real)
           ((real_add:real->real->real)
            ((real_of_num:num->real)(a:num))
           ((real_of_num:num->real)1))
          ((real_add:real->real->real) ((real_of_num:num->real)(b:num))
          ((real_of_num:num->real)1))))
          ((real_of_num:num->real)((all_countings:num->num->num)
                                   ((SUC:num->num) (a:num))
                                  ((SUC:num->num) (b:num)))) [19]
        by MIZ3_HOL_CONTEXT [""; ""; ""] (CONV_TAC REAL_FIELD),13,12,18;
      ((SUC:num->num) (a:num) + (SUC:num->num) (b:num)) *
      (valid_countings:num->num->num) ((SUC:num->num) (a:num))
      ((SUC:num->num) (b:num)) =
      ((SUC:num->num) (a:num) - (SUC:num->num) (b:num)) *
      (all_countings:num->num->num) ((SUC:num->num) (a:num))
      ((SUC:num->num) (b:num))
      ==> (real_of_num:num->real)((valid_countings:num->num->num)
                                  ((SUC:num->num) (a:num))
                                 ((SUC:num->num) (b:num))) =
          (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_sub:real->real->real)
            ((real_of_num:num->real)((SUC:num->num) (a:num)))
           ((real_of_num:num->real)((SUC:num->num) (b:num))))
          ((real_add:real->real->real)
           ((real_of_num:num->real)((SUC:num->num) (a:num)))
          ((real_of_num:num->real)((SUC:num->num) (b:num)))))
          ((real_of_num:num->real)((all_countings:num->num->num)
                                   ((SUC:num->num) (a:num))
                                  ((SUC:num->num) (b:num)))) [20] by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC
  [GSYM REAL_OF_NUM_EQ;
  GSYM REAL_OF_NUM_MUL;
  GSYM REAL_OF_NUM_ADD;
  GSYM REAL_OF_NUM_SUC;
  GSYM REAL_OF_NUM_SUB;
  ARITH_RULE (parse_term "~(a <= b) ==> SUC b <= SUC a")]),13,12,18,19;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_SIMP_TAC [ARITH_RULE (parse_term "a <= b ==> (SUC a - SUC b) = 0")]),13,12,18,20;
    ((SUC:num->num) (a:num) + (SUC:num->num) (b:num)) *
    (valid_countings:num->num->num) ((SUC:num->num) (a:num))
    ((SUC:num->num) (b:num)) =
    ((SUC:num->num) (a:num) - (SUC:num->num) (b:num)) *
    (all_countings:num->num->num) ((SUC:num->num) (a:num))
    ((SUC:num->num) (b:num))
    ==> (real_of_num:num->real)((valid_countings:num->num->num)
                                ((SUC:num->num) (a:num))
                               ((SUC:num->num) (b:num))) =
        (if (a:num) <= (b:num)
         then (real_of_num:num->real)0
         else (real_mul:real->real->real)
              ((real_div:real->real->real)
               ((real_sub:real->real->real)
                ((real_of_num:num->real)((SUC:num->num) (a:num)))
               ((real_of_num:num->real)((SUC:num->num) (b:num))))
              ((real_add:real->real->real)
               ((real_of_num:num->real)((SUC:num->num) (a:num)))
              ((real_of_num:num->real)((SUC:num->num) (b:num)))))
              ((real_of_num:num->real)((all_countings:num->num->num)
                                       ((SUC:num->num) (a:num))
                                      ((SUC:num->num) (b:num))))) [21]
      by MIZ3_HOL_BRANCHES [""; ""] 2 (COND_CASES_TAC),13,12,14,17;
    ((SUC:num->num) (a:num) + (SUC:num->num) (b:num)) *
    (valid_countings:num->num->num) ((SUC:num->num) (a:num))
    ((SUC:num->num) (b:num)) =
    ((SUC:num->num) (a:num) - (SUC:num->num) (b:num)) *
    (binom:num#num->num)
    ((SUC:num->num) (a:num) + (SUC:num->num) (b:num),
     (SUC:num->num) (a:num))
    ==> (real_of_num:num->real)((valid_countings:num->num->num)
                                ((SUC:num->num) (a:num))
                               ((SUC:num->num) (b:num))) =
        (if (SUC:num->num) (a:num) <= (SUC:num->num) (b:num)
         then (real_of_num:num->real)0
         else (real_mul:real->real->real)
              ((real_div:real->real->real)
               ((real_sub:real->real->real)
                ((real_of_num:num->real)((SUC:num->num) (a:num)))
               ((real_of_num:num->real)((SUC:num->num) (b:num))))
              ((real_add:real->real->real)
               ((real_of_num:num->real)((SUC:num->num) (a:num)))
              ((real_of_num:num->real)((SUC:num->num) (b:num)))))
              ((real_of_num:num->real)((all_countings:num->num->num)
                                       ((SUC:num->num) (a:num))
                                      ((SUC:num->num) (b:num))))) [22]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [GSYM ALL_COUNTINGS; LE_SUC]),13,12,21;
    (real_of_num:num->real)((valid_countings:num->num->num)
                            ((SUC:num->num) (a:num))
                           ((SUC:num->num) (b:num))) =
    (if (SUC:num->num) (a:num) <= (SUC:num->num) (b:num)
     then (real_of_num:num->real)0
     else (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_sub:real->real->real)
            ((real_of_num:num->real)((SUC:num->num) (a:num)))
           ((real_of_num:num->real)((SUC:num->num) (b:num))))
          ((real_add:real->real->real)
           ((real_of_num:num->real)((SUC:num->num) (a:num)))
          ((real_of_num:num->real)((SUC:num->num) (b:num)))))
          ((real_of_num:num->real)((all_countings:num->num->num)
                                   ((SUC:num->num) (a:num))
                                  ((SUC:num->num) (b:num))))) [23]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (MP_TAC (SPECL [parse_term "SUC a"; parse_term "SUC b"] VALID_COUNTINGS)),13,12,22;
    (real_of_num:num->real)((valid_countings:num->num->num)
                            ((SUC:num->num) (a:num))
                           ((SUC:num->num) (b:num))) =
    (if (SUC:num->num) (a:num) <= (SUC:num->num) (b:num)
     then if (SUC:num->num) (b:num) = 0
          then (real_of_num:num->real)1
          else (real_of_num:num->real)0
     else (real_mul:real->real->real)
          ((real_div:real->real->real)
           ((real_sub:real->real->real)
            ((real_of_num:num->real)((SUC:num->num) (a:num)))
           ((real_of_num:num->real)((SUC:num->num) (b:num))))
          ((real_add:real->real->real)
           ((real_of_num:num->real)((SUC:num->num) (a:num)))
          ((real_of_num:num->real)((SUC:num->num) (b:num)))))
          ((real_of_num:num->real)((all_countings:num->num->num)
                                   ((SUC:num->num) (a:num))
                                  ((SUC:num->num) (b:num))))) [24]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [LE_REFL; REAL_MUL_LID; LE_0; NOT_SUC; CONJUNCT1 LE]),13,12,23;
  qed
    by MIZ3_HOL_BRANCHES [""; ""] 1 (REWRITE_TAC [ALL_COUNTINGS_0; VALID_COUNTINGS_0]),13,12,24;
qed by MIZ3_HOL_BRANCHES [] 4 (REPEAT INDUCT_TAC),3,4,7,11;
|miz}));;

let empty_mat = prove_by_refinement(
   `interpmat [] [] [[]]`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/main_thms.ml:1:4:empty_mat:0", {miz|(interpmat [] [] [[]]) by REWRITE_TAC [interpmat; ROL_EMPTY; interpsigns; ALL2; partition_line];
|miz}))]);;

(* }}} *)

let empty_sgns = [ARITH_RULE `&1 > &0`];;

let monic_isign_lem = Miz3_inline.prove(
  `(!s c mp p. (!x. c * p x = mp x) ==> c > &0 ==> interpsign s mp Pos ==> interpsign s p Pos) /\
   (!s c mp p. (!x. c * p x = mp x) ==> c < &0 ==> interpsign s mp Pos ==> interpsign s p Neg) /\
   (!s c mp p. (!x. c * p x = mp x) ==> c > &0 ==> interpsign s mp Neg ==> interpsign s p Neg) /\
   (!s c mp p. (!x. c * p x = mp x) ==> c < &0 ==> interpsign s mp Neg ==> interpsign s p Pos) /\
   (!s c mp p. (!x. c * p x = mp x) ==> c > &0 ==> interpsign s mp Zero ==> interpsign s p Zero) /\
   (!s c mp p. (!x. c * p x = mp x) ==> c < &0 ==> interpsign s mp Zero ==> interpsign s p Zero)`,
(* {{{ Proof *)

  ("@binding:Rqe/main_thms.ml:13:4:monic_isign_lem:0", {miz|(!(s:real->bool) (c:real) (mp:real->real) (p:real->real).
     (!(x:real).
          (real_mul:real->real->real) (c:real)
          ((p:real->real) (x:real)) =
          (mp:real->real) (x:real))
     ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
     ==> (interpsign:(real->bool)->(real->real)->sign->bool)
         (s:real->bool)
         (mp:real->real)
         (Pos:sign)
     ==> (interpsign:(real->bool)->(real->real)->sign->bool)
         (s:real->bool)
         (p:real->real)
         (Pos:sign)) /\
(!(s:real->bool) (c:real) (mp:real->real) (p:real->real).
     (!(x:real).
          (real_mul:real->real->real) (c:real)
          ((p:real->real) (x:real)) =
          (mp:real->real) (x:real))
     ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
     ==> (interpsign:(real->bool)->(real->real)->sign->bool)
         (s:real->bool)
         (mp:real->real)
         (Pos:sign)
     ==> (interpsign:(real->bool)->(real->real)->sign->bool)
         (s:real->bool)
         (p:real->real)
         (Neg:sign)) /\
(!(s:real->bool) (c:real) (mp:real->real) (p:real->real).
     (!(x:real).
          (real_mul:real->real->real) (c:real)
          ((p:real->real) (x:real)) =
          (mp:real->real) (x:real))
     ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
     ==> (interpsign:(real->bool)->(real->real)->sign->bool)
         (s:real->bool)
         (mp:real->real)
         (Neg:sign)
     ==> (interpsign:(real->bool)->(real->real)->sign->bool)
         (s:real->bool)
         (p:real->real)
         (Neg:sign)) /\
(!(s:real->bool) (c:real) (mp:real->real) (p:real->real).
     (!(x:real).
          (real_mul:real->real->real) (c:real)
          ((p:real->real) (x:real)) =
          (mp:real->real) (x:real))
     ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
     ==> (interpsign:(real->bool)->(real->real)->sign->bool)
         (s:real->bool)
         (mp:real->real)
         (Neg:sign)
     ==> (interpsign:(real->bool)->(real->real)->sign->bool)
         (s:real->bool)
         (p:real->real)
         (Pos:sign)) /\
(!(s:real->bool) (c:real) (mp:real->real) (p:real->real).
     (!(x:real).
          (real_mul:real->real->real) (c:real)
          ((p:real->real) (x:real)) =
          (mp:real->real) (x:real))
     ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
     ==> (interpsign:(real->bool)->(real->real)->sign->bool)
         (s:real->bool)
         (mp:real->real)
         (Zero:sign)
     ==> (interpsign:(real->bool)->(real->real)->sign->bool)
         (s:real->bool)
         (p:real->real)
         (Zero:sign)) /\
(!(s:real->bool) (c:real) (mp:real->real) (p:real->real).
     (!(x:real).
          (real_mul:real->real->real) (c:real)
          ((p:real->real) (x:real)) =
          (mp:real->real) (x:real))
     ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
     ==> (interpsign:(real->bool)->(real->real)->sign->bool)
         (s:real->bool)
         (mp:real->real)
         (Zero:sign)
     ==> (interpsign:(real->bool)->(real->real)->sign->bool)
         (s:real->bool)
         (p:real->real)
         (Zero:sign)) [1]
proof
  !(s:real->bool) (c:real) (x:real) (mp:real->real) (p:real->real).
      (s:real->bool) (x:real)
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (real_gt:real->real->bool)
                   ((mp:real->real) (x:real))
                   ((real_of_num:num->real)0))
      ==> (real_gt:real->real->bool) (c:real)
          ((real_of_num:num->real)0)
      ==> (!(x:real).
               (real_mul:real->real->real) (c:real)
               ((p:real->real) (x:real)) =
               (mp:real->real) (x:real))
      ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
          ((real_of_num:num->real)0) [2]
  proof
    let s be real->bool;
    let c x be real;
    let mp p be real->real;
    assume (s:real->bool) (x:real) [3];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (real_gt:real->real->bool)
                   ((mp:real->real) (x:real))
                   ((real_of_num:num->real)0) [4];
    assume (real_gt:real->real->bool) (c:real)
           ((real_of_num:num->real)0) [5];
    assume !(x:real).
               (real_mul:real->real->real) (c:real)
               ((p:real->real) (x:real)) =
               (mp:real->real) (x:real) [6];
    (mp:real->real) (x:real) =
    (real_mul:real->real->real) (c:real) ((p:real->real) (x:real))
    ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
    ==> (real_gt:real->real->bool) ((mp:real->real) (x:real))
        ((real_of_num:num->real)0)
    ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0) [7]
    proof
      assume (mp:real->real) (x:real) =
             (real_mul:real->real->real) (c:real)
             ((p:real->real) (x:real)) [8];
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
      ==> (real_lt:real->real->bool) (c:real)
          ((real_of_num:num->real)0) /\
          (real_lt:real->real->bool) ((p:real->real) (x:real))
          ((real_of_num:num->real)0) \/
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (c:real) /\
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((p:real->real) (x:real))
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((p:real->real) (x:real)) [9]
        by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),8;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_MUL_LT; REAL_MUL_GT; real_gt; REAL_ENTIRE]),8,9;
    (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
    ==> (real_gt:real->real->bool) ((mp:real->real) (x:real))
        ((real_of_num:num->real)0)
    ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0) [10]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) ((o) ASSUME_TAC GSYM) (ISPEC (parse_term "x:real")))),6,7;
    (real_gt:real->real->bool) ((mp:real->real) (x:real))
    ((real_of_num:num->real)0)
    ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0) [11]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),6,5,10;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM (fun x -> POP_ASSUM (fun y -> MP_TAC (MATCH_MP y x)))),6,5,4,3,11;
  !(s:real->bool) (c:real) (x:real) (mp:real->real) (p:real->real).
      (s:real->bool) (x:real)
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (real_gt:real->real->bool)
                   ((mp:real->real) (x:real))
                   ((real_of_num:num->real)0))
      ==> (real_lt:real->real->bool) (c:real)
          ((real_of_num:num->real)0)
      ==> (!(x:real).
               (real_mul:real->real->real) (c:real)
               ((p:real->real) (x:real)) =
               (mp:real->real) (x:real))
      ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
          ((real_of_num:num->real)0) [12]
  proof
    let s be real->bool;
    let c x be real;
    let mp p be real->real;
    assume (s:real->bool) (x:real) [13];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (real_gt:real->real->bool)
                   ((mp:real->real) (x:real))
                   ((real_of_num:num->real)0) [14];
    assume (real_lt:real->real->bool) (c:real)
           ((real_of_num:num->real)0) [15];
    assume !(x:real).
               (real_mul:real->real->real) (c:real)
               ((p:real->real) (x:real)) =
               (mp:real->real) (x:real) [16];
    (mp:real->real) (x:real) =
    (real_mul:real->real->real) (c:real) ((p:real->real) (x:real))
    ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
    ==> (real_gt:real->real->bool) ((mp:real->real) (x:real))
        ((real_of_num:num->real)0)
    ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0) [17]
    proof
      assume (mp:real->real) (x:real) =
             (real_mul:real->real->real) (c:real)
             ((p:real->real) (x:real)) [18];
      (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
      ==> (real_lt:real->real->bool) (c:real)
          ((real_of_num:num->real)0) /\
          (real_lt:real->real->bool) ((p:real->real) (x:real))
          ((real_of_num:num->real)0) \/
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (c:real) /\
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((p:real->real) (x:real))
      ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
          ((real_of_num:num->real)0) [19]
        by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),18;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_MUL_LT; REAL_MUL_GT; real_gt; REAL_ENTIRE]),18,19;
    (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
    ==> (real_gt:real->real->bool) ((mp:real->real) (x:real))
        ((real_of_num:num->real)0)
    ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0) [20]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) ((o) ASSUME_TAC GSYM) (ISPEC (parse_term "x:real")))),16,17;
    (real_gt:real->real->bool) ((mp:real->real) (x:real))
    ((real_of_num:num->real)0)
    ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0) [21]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),16,15,20;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM (fun x -> POP_ASSUM (fun y -> MP_TAC (MATCH_MP y x)))),16,15,14,13,21;
  !(s:real->bool) (c:real) (x:real) (mp:real->real) (p:real->real).
      (s:real->bool) (x:real)
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (real_lt:real->real->bool)
                   ((mp:real->real) (x:real))
                   ((real_of_num:num->real)0))
      ==> (real_gt:real->real->bool) (c:real)
          ((real_of_num:num->real)0)
      ==> (!(x:real).
               (real_mul:real->real->real) (c:real)
               ((p:real->real) (x:real)) =
               (mp:real->real) (x:real))
      ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
          ((real_of_num:num->real)0) [22]
  proof
    let s be real->bool;
    let c x be real;
    let mp p be real->real;
    assume (s:real->bool) (x:real) [23];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (real_lt:real->real->bool)
                   ((mp:real->real) (x:real))
                   ((real_of_num:num->real)0) [24];
    assume (real_gt:real->real->bool) (c:real)
           ((real_of_num:num->real)0) [25];
    assume !(x:real).
               (real_mul:real->real->real) (c:real)
               ((p:real->real) (x:real)) =
               (mp:real->real) (x:real) [26];
    (mp:real->real) (x:real) =
    (real_mul:real->real->real) (c:real) ((p:real->real) (x:real))
    ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
    ==> (real_lt:real->real->bool) ((mp:real->real) (x:real))
        ((real_of_num:num->real)0)
    ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0) [27]
    proof
      assume (mp:real->real) (x:real) =
             (real_mul:real->real->real) (c:real)
             ((p:real->real) (x:real)) [28];
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
      ==> (real_lt:real->real->bool) (c:real)
          ((real_of_num:num->real)0) /\
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((p:real->real) (x:real)) \/
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (c:real) /\
          (real_lt:real->real->bool) ((p:real->real) (x:real))
          ((real_of_num:num->real)0)
      ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
          ((real_of_num:num->real)0) [29]
        by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),28;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_MUL_LT; REAL_MUL_GT; real_gt; REAL_ENTIRE]),28,29;
    (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
    ==> (real_lt:real->real->bool) ((mp:real->real) (x:real))
        ((real_of_num:num->real)0)
    ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0) [30]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) ((o) ASSUME_TAC GSYM) (ISPEC (parse_term "x:real")))),26,27;
    (real_lt:real->real->bool) ((mp:real->real) (x:real))
    ((real_of_num:num->real)0)
    ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0) [31]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),26,25,30;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM (fun x -> POP_ASSUM (fun y -> MP_TAC (MATCH_MP y x)))),26,25,24,23,31;
  !(s:real->bool) (c:real) (x:real) (mp:real->real) (p:real->real).
      (s:real->bool) (x:real)
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (real_lt:real->real->bool)
                   ((mp:real->real) (x:real))
                   ((real_of_num:num->real)0))
      ==> (real_lt:real->real->bool) (c:real)
          ((real_of_num:num->real)0)
      ==> (!(x:real).
               (real_mul:real->real->real) (c:real)
               ((p:real->real) (x:real)) =
               (mp:real->real) (x:real))
      ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
          ((real_of_num:num->real)0) [32]
  proof
    let s be real->bool;
    let c x be real;
    let mp p be real->real;
    assume (s:real->bool) (x:real) [33];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (real_lt:real->real->bool)
                   ((mp:real->real) (x:real))
                   ((real_of_num:num->real)0) [34];
    assume (real_lt:real->real->bool) (c:real)
           ((real_of_num:num->real)0) [35];
    assume !(x:real).
               (real_mul:real->real->real) (c:real)
               ((p:real->real) (x:real)) =
               (mp:real->real) (x:real) [36];
    (mp:real->real) (x:real) =
    (real_mul:real->real->real) (c:real) ((p:real->real) (x:real))
    ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
    ==> (real_lt:real->real->bool) ((mp:real->real) (x:real))
        ((real_of_num:num->real)0)
    ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0) [37]
    proof
      assume (mp:real->real) (x:real) =
             (real_mul:real->real->real) (c:real)
             ((p:real->real) (x:real)) [38];
      (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
      ==> (real_lt:real->real->bool) (c:real)
          ((real_of_num:num->real)0) /\
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((p:real->real) (x:real)) \/
          (real_lt:real->real->bool) ((real_of_num:num->real)0)
          (c:real) /\
          (real_lt:real->real->bool) ((p:real->real) (x:real))
          ((real_of_num:num->real)0)
      ==> (real_lt:real->real->bool) ((real_of_num:num->real)0)
          ((p:real->real) (x:real)) [39]
        by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),38;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_MUL_LT; REAL_MUL_GT; real_gt; REAL_ENTIRE]),38,39;
    (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
    ==> (real_lt:real->real->bool) ((mp:real->real) (x:real))
        ((real_of_num:num->real)0)
    ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0) [40]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) ((o) ASSUME_TAC GSYM) (ISPEC (parse_term "x:real")))),36,37;
    (real_lt:real->real->bool) ((mp:real->real) (x:real))
    ((real_of_num:num->real)0)
    ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0) [41]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),36,35,40;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM (fun x -> POP_ASSUM (fun y -> MP_TAC (MATCH_MP y x)))),36,35,34,33,41;
  !(s:real->bool) (c:real) (x:real) (mp:real->real) (p:real->real).
      (s:real->bool) (x:real)
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (mp:real->real) (x:real) = (real_of_num:num->real)0)
      ==> (real_gt:real->real->bool) (c:real)
          ((real_of_num:num->real)0)
      ==> (!(x:real).
               (real_mul:real->real->real) (c:real)
               ((p:real->real) (x:real)) =
               (mp:real->real) (x:real))
      ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [42]
  proof
    let s be real->bool;
    let c x be real;
    let mp p be real->real;
    assume (s:real->bool) (x:real) [43];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (mp:real->real) (x:real) = (real_of_num:num->real)0 [44];
    assume (real_gt:real->real->bool) (c:real)
           ((real_of_num:num->real)0) [45];
    assume !(x:real).
               (real_mul:real->real->real) (c:real)
               ((p:real->real) (x:real)) =
               (mp:real->real) (x:real) [46];
    (mp:real->real) (x:real) =
    (real_mul:real->real->real) (c:real) ((p:real->real) (x:real))
    ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
    ==> (mp:real->real) (x:real) = (real_of_num:num->real)0
    ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [47]
    proof
      assume (mp:real->real) (x:real) =
             (real_mul:real->real->real) (c:real)
             ((p:real->real) (x:real)) [48];
      (real_lt:real->real->bool) ((real_of_num:num->real)0) (c:real)
      ==> (c:real) = (real_of_num:num->real)0 \/
          (p:real->real) (x:real) = (real_of_num:num->real)0
      ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [49]
        by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),48;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_MUL_LT; REAL_MUL_GT; real_gt; REAL_ENTIRE]),48,49;
    (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
    ==> (mp:real->real) (x:real) = (real_of_num:num->real)0
    ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [50]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) ((o) ASSUME_TAC GSYM) (ISPEC (parse_term "x:real")))),46,47;
    (mp:real->real) (x:real) = (real_of_num:num->real)0
    ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [51]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),46,45,50;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM (fun x -> POP_ASSUM (fun y -> MP_TAC (MATCH_MP y x)))),46,45,44,43,51;
  !(s:real->bool) (c:real) (x:real) (mp:real->real) (p:real->real).
      (s:real->bool) (x:real)
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (mp:real->real) (x:real) = (real_of_num:num->real)0)
      ==> (real_lt:real->real->bool) (c:real)
          ((real_of_num:num->real)0)
      ==> (!(x:real).
               (real_mul:real->real->real) (c:real)
               ((p:real->real) (x:real)) =
               (mp:real->real) (x:real))
      ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [52]
  proof
    let s be real->bool;
    let c x be real;
    let mp p be real->real;
    assume (s:real->bool) (x:real) [53];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (mp:real->real) (x:real) = (real_of_num:num->real)0 [54];
    assume (real_lt:real->real->bool) (c:real)
           ((real_of_num:num->real)0) [55];
    assume !(x:real).
               (real_mul:real->real->real) (c:real)
               ((p:real->real) (x:real)) =
               (mp:real->real) (x:real) [56];
    (mp:real->real) (x:real) =
    (real_mul:real->real->real) (c:real) ((p:real->real) (x:real))
    ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
    ==> (mp:real->real) (x:real) = (real_of_num:num->real)0
    ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [57]
    proof
      assume (mp:real->real) (x:real) =
             (real_mul:real->real->real) (c:real)
             ((p:real->real) (x:real)) [58];
      (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
      ==> (c:real) = (real_of_num:num->real)0 \/
          (p:real->real) (x:real) = (real_of_num:num->real)0
      ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [59]
        by MIZ3_HOL_CONTEXT [""] (REAL_ARITH_TAC),58;
    qed
      by MIZ3_HOL_BRANCHES [""] 1 (ASM_REWRITE_TAC [REAL_MUL_LT; REAL_MUL_GT; real_gt; REAL_ENTIRE]),58,59;
    (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
    ==> (mp:real->real) (x:real) = (real_of_num:num->real)0
    ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [60]
      by MIZ3_HOL_BRANCHES [""] 1 (POP_ASSUM ((o) ((o) ASSUME_TAC GSYM) (ISPEC (parse_term "x:real")))),56,57;
    (mp:real->real) (x:real) = (real_of_num:num->real)0
    ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [61]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (POP_ASSUM MP_TAC),56,55,60;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM (fun x -> POP_ASSUM (fun y -> MP_TAC (MATCH_MP y x)))),56,55,54,53,61;
  (!(s:real->bool) (c:real) (mp:real->real) (p:real->real).
       (!(x:real).
            (real_mul:real->real->real) (c:real)
            ((p:real->real) (x:real)) =
            (mp:real->real) (x:real))
       ==> (real_gt:real->real->bool) (c:real)
           ((real_of_num:num->real)0)
       ==> (!(x:real).
                (s:real->bool) (x:real)
                ==> (real_gt:real->real->bool)
                    ((mp:real->real) (x:real))
                    ((real_of_num:num->real)0))
       ==> (!(x:real).
                (s:real->bool) (x:real)
                ==> (real_gt:real->real->bool)
                    ((p:real->real) (x:real))
                    ((real_of_num:num->real)0))) /\
  (!(s:real->bool) (c:real) (mp:real->real) (p:real->real).
       (!(x:real).
            (real_mul:real->real->real) (c:real)
            ((p:real->real) (x:real)) =
            (mp:real->real) (x:real))
       ==> (real_lt:real->real->bool) (c:real)
           ((real_of_num:num->real)0)
       ==> (!(x:real).
                (s:real->bool) (x:real)
                ==> (real_gt:real->real->bool)
                    ((mp:real->real) (x:real))
                    ((real_of_num:num->real)0))
       ==> (!(x:real).
                (s:real->bool) (x:real)
                ==> (real_lt:real->real->bool)
                    ((p:real->real) (x:real))
                    ((real_of_num:num->real)0))) /\
  (!(s:real->bool) (c:real) (mp:real->real) (p:real->real).
       (!(x:real).
            (real_mul:real->real->real) (c:real)
            ((p:real->real) (x:real)) =
            (mp:real->real) (x:real))
       ==> (real_gt:real->real->bool) (c:real)
           ((real_of_num:num->real)0)
       ==> (!(x:real).
                (s:real->bool) (x:real)
                ==> (real_lt:real->real->bool)
                    ((mp:real->real) (x:real))
                    ((real_of_num:num->real)0))
       ==> (!(x:real).
                (s:real->bool) (x:real)
                ==> (real_lt:real->real->bool)
                    ((p:real->real) (x:real))
                    ((real_of_num:num->real)0))) /\
  (!(s:real->bool) (c:real) (mp:real->real) (p:real->real).
       (!(x:real).
            (real_mul:real->real->real) (c:real)
            ((p:real->real) (x:real)) =
            (mp:real->real) (x:real))
       ==> (real_lt:real->real->bool) (c:real)
           ((real_of_num:num->real)0)
       ==> (!(x:real).
                (s:real->bool) (x:real)
                ==> (real_lt:real->real->bool)
                    ((mp:real->real) (x:real))
                    ((real_of_num:num->real)0))
       ==> (!(x:real).
                (s:real->bool) (x:real)
                ==> (real_gt:real->real->bool)
                    ((p:real->real) (x:real))
                    ((real_of_num:num->real)0))) /\
  (!(s:real->bool) (c:real) (mp:real->real) (p:real->real).
       (!(x:real).
            (real_mul:real->real->real) (c:real)
            ((p:real->real) (x:real)) =
            (mp:real->real) (x:real))
       ==> (real_gt:real->real->bool) (c:real)
           ((real_of_num:num->real)0)
       ==> (!(x:real).
                (s:real->bool) (x:real)
                ==> (mp:real->real) (x:real) = (real_of_num:num->real)0)
       ==> (!(x:real).
                (s:real->bool) (x:real)
                ==> (p:real->real) (x:real) = (real_of_num:num->real)0)) /\
  (!(s:real->bool) (c:real) (mp:real->real) (p:real->real).
       (!(x:real).
            (real_mul:real->real->real) (c:real)
            ((p:real->real) (x:real)) =
            (mp:real->real) (x:real))
       ==> (real_lt:real->real->bool) (c:real)
           ((real_of_num:num->real)0)
       ==> (!(x:real).
                (s:real->bool) (x:real)
                ==> (mp:real->real) (x:real) = (real_of_num:num->real)0)
       ==> (!(x:real).
                (s:real->bool) (x:real)
                ==> (p:real->real) (x:real) = (real_of_num:num->real)0)) [62]
    by MIZ3_HOL_BRANCHES [] 6 (REPEAT STRIP_TAC),2,12,22,32,42,52;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interpsign]),62;
|miz}));;

(* }}} *)

let gtpos::ltpos::gtneg::ltneg::gtzero::ltzero::[] = [(Miz3_inline.theorem "@binding:Rqe/main_thms.ml:31:4:gtpos:0" {miz|!(s:real->bool) (c:real) (mp:real->real) (p:real->real).
    (!(x:real).
         (real_mul:real->real->real) (c:real) ((p:real->real) (x:real)) =
         (mp:real->real) (x:real))
    ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
    ==> (interpsign:(real->bool)->(real->real)->sign->bool)
        (s:real->bool)
        (mp:real->real)
        (Pos:sign)
    ==> (interpsign:(real->bool)->(real->real)->sign->bool)
        (s:real->bool)
        (p:real->real)
        (Pos:sign) [1] by exec_tactic "ACCEPT_TAC (List.nth (CONJUNCTS monic_isign_lem) 0)";
|miz});(Miz3_inline.theorem "@binding:Rqe/main_thms.ml:31:11:ltpos:0" {miz|!(s:real->bool) (c:real) (mp:real->real) (p:real->real).
    (!(x:real).
         (real_mul:real->real->real) (c:real) ((p:real->real) (x:real)) =
         (mp:real->real) (x:real))
    ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
    ==> (interpsign:(real->bool)->(real->real)->sign->bool)
        (s:real->bool)
        (mp:real->real)
        (Pos:sign)
    ==> (interpsign:(real->bool)->(real->real)->sign->bool)
        (s:real->bool)
        (p:real->real)
        (Neg:sign) [1] by exec_tactic "ACCEPT_TAC (List.nth (CONJUNCTS monic_isign_lem) 1)";
|miz});(Miz3_inline.theorem "@binding:Rqe/main_thms.ml:31:18:gtneg:0" {miz|!(s:real->bool) (c:real) (mp:real->real) (p:real->real).
    (!(x:real).
         (real_mul:real->real->real) (c:real) ((p:real->real) (x:real)) =
         (mp:real->real) (x:real))
    ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
    ==> (interpsign:(real->bool)->(real->real)->sign->bool)
        (s:real->bool)
        (mp:real->real)
        (Neg:sign)
    ==> (interpsign:(real->bool)->(real->real)->sign->bool)
        (s:real->bool)
        (p:real->real)
        (Neg:sign) [1] by exec_tactic "ACCEPT_TAC (List.nth (CONJUNCTS monic_isign_lem) 2)";
|miz});(Miz3_inline.theorem "@binding:Rqe/main_thms.ml:31:25:ltneg:0" {miz|!(s:real->bool) (c:real) (mp:real->real) (p:real->real).
    (!(x:real).
         (real_mul:real->real->real) (c:real) ((p:real->real) (x:real)) =
         (mp:real->real) (x:real))
    ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
    ==> (interpsign:(real->bool)->(real->real)->sign->bool)
        (s:real->bool)
        (mp:real->real)
        (Neg:sign)
    ==> (interpsign:(real->bool)->(real->real)->sign->bool)
        (s:real->bool)
        (p:real->real)
        (Pos:sign) [1] by exec_tactic "ACCEPT_TAC (List.nth (CONJUNCTS monic_isign_lem) 3)";
|miz});(Miz3_inline.theorem "@binding:Rqe/main_thms.ml:31:32:gtzero:0" {miz|!(s:real->bool) (c:real) (mp:real->real) (p:real->real).
    (!(x:real).
         (real_mul:real->real->real) (c:real) ((p:real->real) (x:real)) =
         (mp:real->real) (x:real))
    ==> (real_gt:real->real->bool) (c:real) ((real_of_num:num->real)0)
    ==> (interpsign:(real->bool)->(real->real)->sign->bool)
        (s:real->bool)
        (mp:real->real)
        (Zero:sign)
    ==> (interpsign:(real->bool)->(real->real)->sign->bool)
        (s:real->bool)
        (p:real->real)
        (Zero:sign) [1] by exec_tactic "ACCEPT_TAC (List.nth (CONJUNCTS monic_isign_lem) 4)";
|miz});(Miz3_inline.theorem "@binding:Rqe/main_thms.ml:31:40:ltzero:0" {miz|!(s:real->bool) (c:real) (mp:real->real) (p:real->real).
    (!(x:real).
         (real_mul:real->real->real) (c:real) ((p:real->real) (x:real)) =
         (mp:real->real) (x:real))
    ==> (real_lt:real->real->bool) (c:real) ((real_of_num:num->real)0)
    ==> (interpsign:(real->bool)->(real->real)->sign->bool)
        (s:real->bool)
        (mp:real->real)
        (Zero:sign)
    ==> (interpsign:(real->bool)->(real->real)->sign->bool)
        (s:real->bool)
        (p:real->real)
        (Zero:sign) [1] by exec_tactic "ACCEPT_TAC (List.nth (CONJUNCTS monic_isign_lem) 5)";
|miz})];;

let main_lem000 = prove_by_refinement(
  `!l n. (LENGTH l = SUC n) ==> 0 < LENGTH l`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/main_thms.ml:33:4:main_lem000:0", {miz|!(l:(?194542)list) (n:num). (LENGTH l = SUC n ==> 0 < LENGTH l)
proof
  forall n.
      LENGTH ([] :(?194542)list) = SUC n
      ==> 0 < LENGTH ([] :(?194542)list) [base] by (REWRITE_TAC [LENGTH] THEN ARITH_TAC);
  now [step]
    let h be ?194542;
    let t be (?194542)list;
    assume forall n. LENGTH t = SUC n ==> 0 < LENGTH t [hyp];
    thus forall n. LENGTH (CONS h t) = SUC n ==> 0 < LENGTH (CONS h t) by ARITH_TAC, hyp;
  end;
qed by LIST_INDUCT_TAC, base, step;
|miz}))]);;

(* }}} *)

let main_lem001 = prove_by_refinement(
  `x <> &0 ==> (LAST l = x) ==> LAST l <> &0`,
[(Miz3_inline.tactic ("@binding:Rqe/main_thms.ml:46:4:main_lem001:0", {miz|parameter x be real;
parameter l be (real)list;
x <> &0 ==> LAST l = x ==> LAST l <> &0 by MESON_TAC [];
|miz}))]);;

let main_lem002 = prove_by_refinement(
  `(x <> y ==> x <> y) /\
   (x < y ==> x <> y) /\
   (x > y ==> x <> y) /\
   (~(x >= y) ==> x <> y) /\
   (~(x <= y) ==> x <> y) /\
   (~(x = y) ==> x <> y)`,
(* {{{ Proof *)

[(Miz3_inline.tactic ("@binding:Rqe/main_thms.ml:50:4:main_lem002:0", {miz|parameter x y be real;
(x <> y ==> x <> y) /\
(x < y ==> x <> y) /\
(x > y ==> x <> y) /\
(~(x >= y) ==> x <> y) /\
(~(x <= y) ==> x <> y) /\
(~(x = y) ==> x <> y) by (REWRITE_TAC [NEQ] THEN REAL_ARITH_TAC);
|miz}))]);;

(* }}} *)

let factor_pos_pos = prove_by_refinement(
  `interpsign s (\x. &0 + x * &1) Pos ==> interpsign s p Pos ==>
   (!x. x pow k * p x = q x) ==> interpsign s q Pos`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/main_thms.ml:65:4:factor_pos_pos:0", {miz|parameter k be num;
parameter p q be real->real;
parameter s be real->bool;
(interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
(\(x:real).
     (real_add:real->real->real) ((real_of_num:num->real)0)
     ((real_mul:real->real->real) (x:real) ((real_of_num:num->real)1)))
(Pos:sign)
==> (interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
    (p:real->real)
    (Pos:sign)
==> (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
         ((p:real->real) (x:real)) =
         (q:real->real) (x:real))
==> (interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
    (q:real->real)
    (Pos:sign) [1]
proof
  !(x:real).
      (s:real->bool) (x:real)
      ==> (!(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) =
               (q:real->real) (x:real))
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
                   ((real_of_num:num->real)0))
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (real_gt:real->real->bool) (x:real)
                   ((real_of_num:num->real)0))
      ==> (real_gt:real->real->bool) ((q:real->real) (x:real))
          ((real_of_num:num->real)0) [2]
  proof
    let x be real;
    assume (s:real->bool) (x:real) [3];
    assume !(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) =
               (q:real->real) (x:real) [4];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
                   ((real_of_num:num->real)0) [5];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (real_gt:real->real->bool) (x:real)
                   ((real_of_num:num->real)0) [6];
    (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
         ((p:real->real) (x:real)) =
         (q:real->real) (x:real))
    ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0)
    ==> (real_gt:real->real->bool) (x:real) ((real_of_num:num->real)0)
    ==> (real_gt:real->real->bool) ((q:real->real) (x:real))
        ((real_of_num:num->real)0) [7]
    proof
      assume !(x:real).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) (k:num))
                 ((p:real->real) (x:real)) =
                 (q:real->real) (x:real) [8];
      assume (real_gt:real->real->bool) ((p:real->real) (x:real))
             ((real_of_num:num->real)0) [9];
      assume (real_gt:real->real->bool) (x:real)
             ((real_of_num:num->real)0) [10];
      (q:real->real) (x:real) =
      (real_mul:real->real->real)
      ((real_pow:real->num->real) (x:real) (k:num))
      ((p:real->real) (x:real))
      ==> (real_gt:real->real->bool) ((q:real->real) (x:real))
          ((real_of_num:num->real)0) [11]
      proof
        assume (q:real->real) (x:real) =
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) [12];
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) (x:real) (k:num)) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((p:real->real) (x:real)) [13]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [REAL_POW_LT; real_gt]),10,9,12;
        (real_lt:real->real->bool)
        ((real_pow:real->num->real) (x:real) (k:num))
        ((real_of_num:num->real)0) /\
        (real_lt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0) \/
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) (x:real) (k:num)) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((p:real->real) (x:real)) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISJ2_TAC),10,9,12,13;
        (real_gt:real->real->bool)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
        ((p:real->real) (x:real)))
        ((real_of_num:num->real)0) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_GT; real_gt]),10,9,12,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),10,9,12,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM ((o) ((o) ASSUME_TAC (ISPEC rx)) GSYM)),10,9,8,11;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM (fun x -> RULE_ASSUM_TAC (fun y -> try MATCH_MP y x with | _ -> y))),6,5,4,3,7;
  (!(x:real).
       (s:real->bool) (x:real)
       ==> (real_gt:real->real->bool) (x:real)
           ((real_of_num:num->real)0))
  ==> (!(x:real).
           (s:real->bool) (x:real)
           ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
               ((real_of_num:num->real)0))
  ==> (!(x:real).
           (real_mul:real->real->real)
           ((real_pow:real->num->real) (x:real) (k:num))
           ((p:real->real) (x:real)) =
           (q:real->real) (x:real))
  ==> (!(x:real).
           (s:real->bool) (x:real)
           ==> (real_gt:real->real->bool) ((q:real->real) (x:real))
               ((real_of_num:num->real)0)) [16]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interpsign; REAL_ADD_LID; REAL_MUL_RID]),16;
|miz}))]);;
(* }}} *)

let factor_pos_neg = prove_by_refinement(
  `interpsign s (\x. &0 + x * &1) Pos ==> interpsign s p Neg ==>
   (!x. x pow k * p x = q x) ==> interpsign s q Neg`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/main_thms.ml:81:4:factor_pos_neg:0", {miz|parameter k be num;
parameter p q be real->real;
parameter s be real->bool;
(interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
(\(x:real).
     (real_add:real->real->real) ((real_of_num:num->real)0)
     ((real_mul:real->real->real) (x:real) ((real_of_num:num->real)1)))
(Pos:sign)
==> (interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
    (p:real->real)
    (Neg:sign)
==> (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
         ((p:real->real) (x:real)) =
         (q:real->real) (x:real))
==> (interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
    (q:real->real)
    (Neg:sign) [1]
proof
  !(x:real).
      (s:real->bool) (x:real)
      ==> (!(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) =
               (q:real->real) (x:real))
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
                   ((real_of_num:num->real)0))
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (real_gt:real->real->bool) (x:real)
                   ((real_of_num:num->real)0))
      ==> (real_lt:real->real->bool) ((q:real->real) (x:real))
          ((real_of_num:num->real)0) [2]
  proof
    let x be real;
    assume (s:real->bool) (x:real) [3];
    assume !(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) =
               (q:real->real) (x:real) [4];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
                   ((real_of_num:num->real)0) [5];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (real_gt:real->real->bool) (x:real)
                   ((real_of_num:num->real)0) [6];
    (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
         ((p:real->real) (x:real)) =
         (q:real->real) (x:real))
    ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0)
    ==> (real_gt:real->real->bool) (x:real) ((real_of_num:num->real)0)
    ==> (real_lt:real->real->bool) ((q:real->real) (x:real))
        ((real_of_num:num->real)0) [7]
    proof
      assume !(x:real).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) (k:num))
                 ((p:real->real) (x:real)) =
                 (q:real->real) (x:real) [8];
      assume (real_lt:real->real->bool) ((p:real->real) (x:real))
             ((real_of_num:num->real)0) [9];
      assume (real_gt:real->real->bool) (x:real)
             ((real_of_num:num->real)0) [10];
      (q:real->real) (x:real) =
      (real_mul:real->real->real)
      ((real_pow:real->num->real) (x:real) (k:num))
      ((p:real->real) (x:real))
      ==> (real_lt:real->real->bool) ((q:real->real) (x:real))
          ((real_of_num:num->real)0) [11]
      proof
        assume (q:real->real) (x:real) =
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) [12];
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) (x:real) (k:num)) /\
        (real_lt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0) [13]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_MESON_TAC [REAL_POW_LT; real_gt]),10,9,12;
        (real_lt:real->real->bool)
        ((real_pow:real->num->real) (x:real) (k:num))
        ((real_of_num:num->real)0) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((p:real->real) (x:real)) \/
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) (x:real) (k:num)) /\
        (real_lt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0) [14]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (DISJ2_TAC),10,9,12,13;
        (real_lt:real->real->bool)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
        ((p:real->real) (x:real)))
        ((real_of_num:num->real)0) [15]
          by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_LT; real_gt]),10,9,12,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),10,9,12,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM ((o) ((o) ASSUME_TAC (ISPEC rx)) GSYM)),10,9,8,11;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM (fun x -> RULE_ASSUM_TAC (fun y -> try MATCH_MP y x with | _ -> y))),6,5,4,3,7;
  (!(x:real).
       (s:real->bool) (x:real)
       ==> (real_gt:real->real->bool) (x:real)
           ((real_of_num:num->real)0))
  ==> (!(x:real).
           (s:real->bool) (x:real)
           ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
               ((real_of_num:num->real)0))
  ==> (!(x:real).
           (real_mul:real->real->real)
           ((real_pow:real->num->real) (x:real) (k:num))
           ((p:real->real) (x:real)) =
           (q:real->real) (x:real))
  ==> (!(x:real).
           (s:real->bool) (x:real)
           ==> (real_lt:real->real->bool) ((q:real->real) (x:real))
               ((real_of_num:num->real)0)) [16]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interpsign; REAL_ADD_LID; REAL_MUL_RID]),16;
|miz}))]);;
(* }}} *)

let factor_pos_zero = prove_by_refinement(
  `interpsign s (\x. &0 + x * &1) Pos ==> interpsign s p Zero ==>
   (!x. x pow k * p x = q x) ==> interpsign s q Zero`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/main_thms.ml:97:4:factor_pos_zero:0", {miz|parameter k be num;
parameter p q be real->real;
parameter s be real->bool;
(interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
(\(x:real).
     (real_add:real->real->real) ((real_of_num:num->real)0)
     ((real_mul:real->real->real) (x:real) ((real_of_num:num->real)1)))
(Pos:sign)
==> (interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
    (p:real->real)
    (Zero:sign)
==> (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
         ((p:real->real) (x:real)) =
         (q:real->real) (x:real))
==> (interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
    (q:real->real)
    (Zero:sign) [1]
proof
  !(x:real).
      (s:real->bool) (x:real)
      ==> (!(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) =
               (q:real->real) (x:real))
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (p:real->real) (x:real) = (real_of_num:num->real)0)
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (real_gt:real->real->bool) (x:real)
                   ((real_of_num:num->real)0))
      ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [2]
  proof
    let x be real;
    assume (s:real->bool) (x:real) [3];
    assume !(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) =
               (q:real->real) (x:real) [4];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [5];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (real_gt:real->real->bool) (x:real)
                   ((real_of_num:num->real)0) [6];
    (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
         ((p:real->real) (x:real)) =
         (q:real->real) (x:real))
    ==> (p:real->real) (x:real) = (real_of_num:num->real)0
    ==> (real_gt:real->real->bool) (x:real) ((real_of_num:num->real)0)
    ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [7]
    proof
      assume !(x:real).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) (k:num))
                 ((p:real->real) (x:real)) =
                 (q:real->real) (x:real) [8];
      assume (p:real->real) (x:real) = (real_of_num:num->real)0 [9];
      assume (real_gt:real->real->bool) (x:real)
             ((real_of_num:num->real)0) [10];
      (q:real->real) (x:real) =
      (real_mul:real->real->real)
      ((real_pow:real->num->real) (x:real) (k:num))
      ((p:real->real) (x:real))
      ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [11]
      proof
        assume (q:real->real) (x:real) =
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) [12];
        (real_mul:real->real->real)
        ((real_pow:real->num->real) (x:real) (k:num))
        ((real_of_num:num->real)0) =
        (real_of_num:num->real)0 [13]
          by MIZ3_HOL_CONTEXT [""; ""; ""] (REWRITE_TAC [REAL_MUL_LT; REAL_ENTIRE; real_gt]),10,9,12;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),10,9,12,13;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (POP_ASSUM ((o) ((o) ASSUME_TAC (ISPEC rx)) GSYM)),10,9,8,11;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM (fun x -> RULE_ASSUM_TAC (fun y -> try MATCH_MP y x with | _ -> y))),6,5,4,3,7;
  (!(x:real).
       (s:real->bool) (x:real)
       ==> (real_gt:real->real->bool) (x:real)
           ((real_of_num:num->real)0))
  ==> (!(x:real).
           (s:real->bool) (x:real)
           ==> (p:real->real) (x:real) = (real_of_num:num->real)0)
  ==> (!(x:real).
           (real_mul:real->real->real)
           ((real_pow:real->num->real) (x:real) (k:num))
           ((p:real->real) (x:real)) =
           (q:real->real) (x:real))
  ==> (!(x:real).
           (s:real->bool) (x:real)
           ==> (q:real->real) (x:real) = (real_of_num:num->real)0) [14]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interpsign; REAL_ADD_LID; REAL_MUL_RID]),14;
|miz}))]);;
(* }}} *)

let factor_zero_pos = prove_by_refinement(
  `interpsign s (\x. &0 + x * &1) Zero ==> interpsign s p Pos ==> ~(k = 0) ==>
   (!x. x pow k * p x = q x) ==> interpsign s q Zero`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/main_thms.ml:111:4:factor_zero_pos:0", {miz|parameter k be num;
parameter p q be real->real;
parameter s be real->bool;
(interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
(\(x:real).
     (real_add:real->real->real) ((real_of_num:num->real)0)
     ((real_mul:real->real->real) (x:real) ((real_of_num:num->real)1)))
(Zero:sign)
==> (interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
    (p:real->real)
    (Pos:sign)
==> ~((k:num) = 0)
==> (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
         ((p:real->real) (x:real)) =
         (q:real->real) (x:real))
==> (interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
    (q:real->real)
    (Zero:sign) [1]
proof
  !(x:real).
      (s:real->bool) (x:real)
      ==> (!(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) =
               (q:real->real) (x:real))
      ==> ~((k:num) = 0)
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
                   ((real_of_num:num->real)0))
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (x:real) = (real_of_num:num->real)0)
      ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [2]
  proof
    let x be real;
    assume (s:real->bool) (x:real) [3];
    assume !(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) =
               (q:real->real) (x:real) [4];
    assume ~((k:num) = 0) [5];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
                   ((real_of_num:num->real)0) [6];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (x:real) = (real_of_num:num->real)0 [7];
    (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
         ((p:real->real) (x:real)) =
         (q:real->real) (x:real))
    ==> ~((k:num) = 0)
    ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0)
    ==> (x:real) = (real_of_num:num->real)0
    ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [8]
    proof
      assume !(x:real).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) (k:num))
                 ((p:real->real) (x:real)) =
                 (q:real->real) (x:real) [9];
      assume ~((k:num) = 0) [10];
      assume (real_gt:real->real->bool) ((p:real->real) (x:real))
             ((real_of_num:num->real)0) [11];
      assume (x:real) = (real_of_num:num->real)0 [12];
      (q:real->real) (x:real) =
      (real_mul:real->real->real)
      ((real_pow:real->num->real) (x:real) (k:num))
      ((p:real->real) (x:real))
      ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [13]
      proof
        assume (q:real->real) (x:real) =
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) [14];
        (real_pow:real->num->real) ((real_of_num:num->real)0) (k:num) =
        (real_of_num:num->real)0 [15]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [POW_0; num_CASES]),12,11,10,14;
        (real_pow:real->num->real) ((real_of_num:num->real)0) (k:num) =
        (real_of_num:num->real)0 \/
        (p:real->real) ((real_of_num:num->real)0) =
        (real_of_num:num->real)0 [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISJ1_TAC),12,11,10,14,15;
        (real_mul:real->real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)0) (k:num))
        ((p:real->real) ((real_of_num:num->real)0)) =
        (real_of_num:num->real)0 [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_GT; REAL_MUL_LT; REAL_ENTIRE]),12,11,10,14,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),12,11,10,14,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM ((o) ((o) ASSUME_TAC (ISPEC rx)) GSYM)),12,11,10,9,13;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> RULE_ASSUM_TAC (fun y -> try MATCH_MP y x with | _ -> y))),7,6,5,4,3,8;
  (!(x:real).
       (s:real->bool) (x:real) ==> (x:real) = (real_of_num:num->real)0)
  ==> (!(x:real).
           (s:real->bool) (x:real)
           ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
               ((real_of_num:num->real)0))
  ==> ~((k:num) = 0)
  ==> (!(x:real).
           (real_mul:real->real->real)
           ((real_pow:real->num->real) (x:real) (k:num))
           ((p:real->real) (x:real)) =
           (q:real->real) (x:real))
  ==> (!(x:real).
           (s:real->bool) (x:real)
           ==> (q:real->real) (x:real) = (real_of_num:num->real)0) [18]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interpsign; REAL_ADD_LID; REAL_MUL_RID]),18;
|miz}))]);;
(* }}} *)

let factor_zero_neg = prove_by_refinement(
  `interpsign s (\x. &0 + x * &1) Zero ==> interpsign s p Neg ==> ~(k = 0) ==>
   (!x. x pow k * p x = q x) ==> interpsign s q Zero`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/main_thms.ml:127:4:factor_zero_neg:0", {miz|parameter k be num;
parameter p q be real->real;
parameter s be real->bool;
(interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
(\(x:real).
     (real_add:real->real->real) ((real_of_num:num->real)0)
     ((real_mul:real->real->real) (x:real) ((real_of_num:num->real)1)))
(Zero:sign)
==> (interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
    (p:real->real)
    (Neg:sign)
==> ~((k:num) = 0)
==> (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
         ((p:real->real) (x:real)) =
         (q:real->real) (x:real))
==> (interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
    (q:real->real)
    (Zero:sign) [1]
proof
  !(x:real).
      (s:real->bool) (x:real)
      ==> (!(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) =
               (q:real->real) (x:real))
      ==> ~((k:num) = 0)
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
                   ((real_of_num:num->real)0))
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (x:real) = (real_of_num:num->real)0)
      ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [2]
  proof
    let x be real;
    assume (s:real->bool) (x:real) [3];
    assume !(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) =
               (q:real->real) (x:real) [4];
    assume ~((k:num) = 0) [5];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
                   ((real_of_num:num->real)0) [6];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (x:real) = (real_of_num:num->real)0 [7];
    (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
         ((p:real->real) (x:real)) =
         (q:real->real) (x:real))
    ==> ~((k:num) = 0)
    ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0)
    ==> (x:real) = (real_of_num:num->real)0
    ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [8]
    proof
      assume !(x:real).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) (k:num))
                 ((p:real->real) (x:real)) =
                 (q:real->real) (x:real) [9];
      assume ~((k:num) = 0) [10];
      assume (real_lt:real->real->bool) ((p:real->real) (x:real))
             ((real_of_num:num->real)0) [11];
      assume (x:real) = (real_of_num:num->real)0 [12];
      (q:real->real) (x:real) =
      (real_mul:real->real->real)
      ((real_pow:real->num->real) (x:real) (k:num))
      ((p:real->real) (x:real))
      ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [13]
      proof
        assume (q:real->real) (x:real) =
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) [14];
        (real_pow:real->num->real) ((real_of_num:num->real)0) (k:num) =
        (real_of_num:num->real)0 [15]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_MESON_TAC [POW_0; num_CASES]),12,11,10,14;
        (real_pow:real->num->real) ((real_of_num:num->real)0) (k:num) =
        (real_of_num:num->real)0 \/
        (p:real->real) ((real_of_num:num->real)0) =
        (real_of_num:num->real)0 [16]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (DISJ1_TAC),12,11,10,14,15;
        (real_mul:real->real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)0) (k:num))
        ((p:real->real) ((real_of_num:num->real)0)) =
        (real_of_num:num->real)0 [17]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_GT; REAL_MUL_LT; REAL_ENTIRE]),12,11,10,14,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),12,11,10,14,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM ((o) ((o) ASSUME_TAC (ISPEC rx)) GSYM)),12,11,10,9,13;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> RULE_ASSUM_TAC (fun y -> try MATCH_MP y x with | _ -> y))),7,6,5,4,3,8;
  (!(x:real).
       (s:real->bool) (x:real) ==> (x:real) = (real_of_num:num->real)0)
  ==> (!(x:real).
           (s:real->bool) (x:real)
           ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
               ((real_of_num:num->real)0))
  ==> ~((k:num) = 0)
  ==> (!(x:real).
           (real_mul:real->real->real)
           ((real_pow:real->num->real) (x:real) (k:num))
           ((p:real->real) (x:real)) =
           (q:real->real) (x:real))
  ==> (!(x:real).
           (s:real->bool) (x:real)
           ==> (q:real->real) (x:real) = (real_of_num:num->real)0) [18]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interpsign; REAL_ADD_LID; REAL_MUL_RID]),18;
|miz}))]);;
(* }}} *)

let factor_zero_zero = prove_by_refinement(
  `interpsign s (\x. &0 + x * &1) Zero ==> interpsign s p Zero ==> ~(k = 0) ==>
   (!x. x pow k * p x = q x) ==> interpsign s q Zero`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/main_thms.ml:143:4:factor_zero_zero:0", {miz|parameter k be num;
parameter p q be real->real;
parameter s be real->bool;
(interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
(\(x:real).
     (real_add:real->real->real) ((real_of_num:num->real)0)
     ((real_mul:real->real->real) (x:real) ((real_of_num:num->real)1)))
(Zero:sign)
==> (interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
    (p:real->real)
    (Zero:sign)
==> ~((k:num) = 0)
==> (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
         ((p:real->real) (x:real)) =
         (q:real->real) (x:real))
==> (interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
    (q:real->real)
    (Zero:sign) [1]
proof
  !(x:real).
      (s:real->bool) (x:real)
      ==> (!(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) =
               (q:real->real) (x:real))
      ==> ~((k:num) = 0)
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (p:real->real) (x:real) = (real_of_num:num->real)0)
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (x:real) = (real_of_num:num->real)0)
      ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [2]
  proof
    let x be real;
    assume (s:real->bool) (x:real) [3];
    assume !(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) =
               (q:real->real) (x:real) [4];
    assume ~((k:num) = 0) [5];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [6];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (x:real) = (real_of_num:num->real)0 [7];
    (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
         ((p:real->real) (x:real)) =
         (q:real->real) (x:real))
    ==> ~((k:num) = 0)
    ==> (p:real->real) (x:real) = (real_of_num:num->real)0
    ==> (x:real) = (real_of_num:num->real)0
    ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [8]
    proof
      assume !(x:real).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) (k:num))
                 ((p:real->real) (x:real)) =
                 (q:real->real) (x:real) [9];
      assume ~((k:num) = 0) [10];
      assume (p:real->real) (x:real) = (real_of_num:num->real)0 [11];
      assume (x:real) = (real_of_num:num->real)0 [12];
      (q:real->real) (x:real) =
      (real_mul:real->real->real)
      ((real_pow:real->num->real) (x:real) (k:num))
      ((p:real->real) (x:real))
      ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [13]
      proof
        assume (q:real->real) (x:real) =
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) [14];
        (real_mul:real->real->real)
        ((real_pow:real->num->real) ((real_of_num:num->real)0) (k:num))
        ((real_of_num:num->real)0) =
        (real_of_num:num->real)0 [15]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (REAL_ARITH_TAC),12,11,10,14;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),12,11,10,14,15;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""] 1 (POP_ASSUM ((o) ((o) ASSUME_TAC (ISPEC rx)) GSYM)),12,11,10,9,13;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> RULE_ASSUM_TAC (fun y -> try MATCH_MP y x with | _ -> y))),7,6,5,4,3,8;
  (!(x:real).
       (s:real->bool) (x:real) ==> (x:real) = (real_of_num:num->real)0)
  ==> (!(x:real).
           (s:real->bool) (x:real)
           ==> (p:real->real) (x:real) = (real_of_num:num->real)0)
  ==> ~((k:num) = 0)
  ==> (!(x:real).
           (real_mul:real->real->real)
           ((real_pow:real->num->real) (x:real) (k:num))
           ((p:real->real) (x:real)) =
           (q:real->real) (x:real))
  ==> (!(x:real).
           (s:real->bool) (x:real)
           ==> (q:real->real) (x:real) = (real_of_num:num->real)0) [16]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interpsign; REAL_ADD_LID; REAL_MUL_RID]),16;
|miz}))]);;
(* }}} *)

let factor_neg_even_pos = prove_by_refinement(
  `interpsign s (\x. &0 + x * &1) Neg ==> interpsign s p Pos ==> EVEN k ==> ~(k = 0) ==>
   (!x. x pow k * p x = q x) ==> interpsign s q Pos`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/main_thms.ml:157:4:factor_neg_even_pos:0", {miz|parameter k be num;
parameter p q be real->real;
parameter s be real->bool;
(interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
(\(x:real).
     (real_add:real->real->real) ((real_of_num:num->real)0)
     ((real_mul:real->real->real) (x:real) ((real_of_num:num->real)1)))
(Neg:sign)
==> (interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
    (p:real->real)
    (Pos:sign)
==> (EVEN:num->bool) (k:num)
==> ~((k:num) = 0)
==> (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
         ((p:real->real) (x:real)) =
         (q:real->real) (x:real))
==> (interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
    (q:real->real)
    (Pos:sign) [1]
proof
  !(x:real).
      (s:real->bool) (x:real)
      ==> (!(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) =
               (q:real->real) (x:real))
      ==> ~((k:num) = 0)
      ==> (EVEN:num->bool) (k:num)
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
                   ((real_of_num:num->real)0))
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (real_lt:real->real->bool) (x:real)
                   ((real_of_num:num->real)0))
      ==> (real_gt:real->real->bool) ((q:real->real) (x:real))
          ((real_of_num:num->real)0) [2]
  proof
    let x be real;
    assume (s:real->bool) (x:real) [3];
    assume !(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) =
               (q:real->real) (x:real) [4];
    assume ~((k:num) = 0) [5];
    assume (EVEN:num->bool) (k:num) [6];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
                   ((real_of_num:num->real)0) [7];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (real_lt:real->real->bool) (x:real)
                   ((real_of_num:num->real)0) [8];
    (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
         ((p:real->real) (x:real)) =
         (q:real->real) (x:real))
    ==> ~((k:num) = 0)
    ==> (EVEN:num->bool) (k:num)
    ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0)
    ==> (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)
    ==> (real_gt:real->real->bool) ((q:real->real) (x:real))
        ((real_of_num:num->real)0) [9]
    proof
      assume !(x:real).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) (k:num))
                 ((p:real->real) (x:real)) =
                 (q:real->real) (x:real) [10];
      assume ~((k:num) = 0) [11];
      assume (EVEN:num->bool) (k:num) [12];
      assume (real_gt:real->real->bool) ((p:real->real) (x:real))
             ((real_of_num:num->real)0) [13];
      assume (real_lt:real->real->bool) (x:real)
             ((real_of_num:num->real)0) [14];
      (q:real->real) (x:real) =
      (real_mul:real->real->real)
      ((real_pow:real->num->real) (x:real) (k:num))
      ((p:real->real) (x:real))
      ==> (real_gt:real->real->bool) ((q:real->real) (x:real))
          ((real_of_num:num->real)0) [15]
      proof
        assume (q:real->real) (x:real) =
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) [16];
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) (x:real) (k:num)) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((p:real->real) (x:real)) [17]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_POW_LT; real_gt; PARITY_POW_LT]),14,13,12,11,16;
        (real_lt:real->real->bool)
        ((real_pow:real->num->real) (x:real) (k:num))
        ((real_of_num:num->real)0) /\
        (real_lt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0) \/
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) (x:real) (k:num)) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((p:real->real) (x:real)) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISJ2_TAC),14,13,12,11,16,17;
        (real_gt:real->real->bool)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
        ((p:real->real) (x:real)))
        ((real_of_num:num->real)0) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_GT; REAL_MUL_LT; real_gt]),14,13,12,11,16,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),14,13,12,11,16,19;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM ((o) ((o) ASSUME_TAC (ISPEC rx)) GSYM)),14,13,12,11,10,15;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> RULE_ASSUM_TAC (fun y -> try MATCH_MP y x with | _ -> y))),8,7,6,5,4,3,9;
  (!(x:real).
       (s:real->bool) (x:real)
       ==> (real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0))
  ==> (!(x:real).
           (s:real->bool) (x:real)
           ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
               ((real_of_num:num->real)0))
  ==> (EVEN:num->bool) (k:num)
  ==> ~((k:num) = 0)
  ==> (!(x:real).
           (real_mul:real->real->real)
           ((real_pow:real->num->real) (x:real) (k:num))
           ((p:real->real) (x:real)) =
           (q:real->real) (x:real))
  ==> (!(x:real).
           (s:real->bool) (x:real)
           ==> (real_gt:real->real->bool) ((q:real->real) (x:real))
               ((real_of_num:num->real)0)) [20]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interpsign; REAL_ADD_LID; REAL_MUL_RID]),20;
|miz}))]);;
(* }}} *)

let factor_neg_even_neg = prove_by_refinement(
  `interpsign s (\x. &0 + x * &1) Neg ==> interpsign s p Neg ==> EVEN k ==> ~(k = 0) ==>
   (!x. x pow k * p x = q x) ==> interpsign s q Neg`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/main_thms.ml:173:4:factor_neg_even_neg:0", {miz|parameter k be num;
parameter p q be real->real;
parameter s be real->bool;
(interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
(\(x:real).
     (real_add:real->real->real) ((real_of_num:num->real)0)
     ((real_mul:real->real->real) (x:real) ((real_of_num:num->real)1)))
(Neg:sign)
==> (interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
    (p:real->real)
    (Neg:sign)
==> (EVEN:num->bool) (k:num)
==> ~((k:num) = 0)
==> (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
         ((p:real->real) (x:real)) =
         (q:real->real) (x:real))
==> (interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
    (q:real->real)
    (Neg:sign) [1]
proof
  !(x:real).
      (s:real->bool) (x:real)
      ==> (!(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) =
               (q:real->real) (x:real))
      ==> ~((k:num) = 0)
      ==> (EVEN:num->bool) (k:num)
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
                   ((real_of_num:num->real)0))
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (real_lt:real->real->bool) (x:real)
                   ((real_of_num:num->real)0))
      ==> (real_lt:real->real->bool) ((q:real->real) (x:real))
          ((real_of_num:num->real)0) [2]
  proof
    let x be real;
    assume (s:real->bool) (x:real) [3];
    assume !(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) =
               (q:real->real) (x:real) [4];
    assume ~((k:num) = 0) [5];
    assume (EVEN:num->bool) (k:num) [6];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
                   ((real_of_num:num->real)0) [7];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (real_lt:real->real->bool) (x:real)
                   ((real_of_num:num->real)0) [8];
    (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
         ((p:real->real) (x:real)) =
         (q:real->real) (x:real))
    ==> ~((k:num) = 0)
    ==> (EVEN:num->bool) (k:num)
    ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0)
    ==> (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)
    ==> (real_lt:real->real->bool) ((q:real->real) (x:real))
        ((real_of_num:num->real)0) [9]
    proof
      assume !(x:real).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) (k:num))
                 ((p:real->real) (x:real)) =
                 (q:real->real) (x:real) [10];
      assume ~((k:num) = 0) [11];
      assume (EVEN:num->bool) (k:num) [12];
      assume (real_lt:real->real->bool) ((p:real->real) (x:real))
             ((real_of_num:num->real)0) [13];
      assume (real_lt:real->real->bool) (x:real)
             ((real_of_num:num->real)0) [14];
      (q:real->real) (x:real) =
      (real_mul:real->real->real)
      ((real_pow:real->num->real) (x:real) (k:num))
      ((p:real->real) (x:real))
      ==> (real_lt:real->real->bool) ((q:real->real) (x:real))
          ((real_of_num:num->real)0) [15]
      proof
        assume (q:real->real) (x:real) =
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) [16];
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) (x:real) (k:num)) /\
        (real_lt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0) [17]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_POW_LT; real_gt; PARITY_POW_LT]),14,13,12,11,16;
        (real_lt:real->real->bool)
        ((real_pow:real->num->real) (x:real) (k:num))
        ((real_of_num:num->real)0) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((p:real->real) (x:real)) \/
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) (x:real) (k:num)) /\
        (real_lt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISJ2_TAC),14,13,12,11,16,17;
        (real_lt:real->real->bool)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
        ((p:real->real) (x:real)))
        ((real_of_num:num->real)0) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_GT; REAL_MUL_LT; real_gt]),14,13,12,11,16,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),14,13,12,11,16,19;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM ((o) ((o) ASSUME_TAC (ISPEC rx)) GSYM)),14,13,12,11,10,15;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> RULE_ASSUM_TAC (fun y -> try MATCH_MP y x with | _ -> y))),8,7,6,5,4,3,9;
  (!(x:real).
       (s:real->bool) (x:real)
       ==> (real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0))
  ==> (!(x:real).
           (s:real->bool) (x:real)
           ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
               ((real_of_num:num->real)0))
  ==> (EVEN:num->bool) (k:num)
  ==> ~((k:num) = 0)
  ==> (!(x:real).
           (real_mul:real->real->real)
           ((real_pow:real->num->real) (x:real) (k:num))
           ((p:real->real) (x:real)) =
           (q:real->real) (x:real))
  ==> (!(x:real).
           (s:real->bool) (x:real)
           ==> (real_lt:real->real->bool) ((q:real->real) (x:real))
               ((real_of_num:num->real)0)) [20]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interpsign; REAL_ADD_LID; REAL_MUL_RID]),20;
|miz}))]);;
(* }}} *)

let factor_neg_even_zero = prove_by_refinement(
  `interpsign s (\x. &0 + x * &1) Neg ==> interpsign s p Zero ==> EVEN k ==> ~(k = 0) ==>
   (!x. x pow k * p x = q x) ==> interpsign s q Zero`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/main_thms.ml:189:4:factor_neg_even_zero:0", {miz|parameter k be num;
parameter p q be real->real;
parameter s be real->bool;
(interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
(\(x:real).
     (real_add:real->real->real) ((real_of_num:num->real)0)
     ((real_mul:real->real->real) (x:real) ((real_of_num:num->real)1)))
(Neg:sign)
==> (interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
    (p:real->real)
    (Zero:sign)
==> (EVEN:num->bool) (k:num)
==> ~((k:num) = 0)
==> (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
         ((p:real->real) (x:real)) =
         (q:real->real) (x:real))
==> (interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
    (q:real->real)
    (Zero:sign) [1]
proof
  !(x:real).
      (s:real->bool) (x:real)
      ==> (!(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) =
               (q:real->real) (x:real))
      ==> ~((k:num) = 0)
      ==> (EVEN:num->bool) (k:num)
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (p:real->real) (x:real) = (real_of_num:num->real)0)
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (real_lt:real->real->bool) (x:real)
                   ((real_of_num:num->real)0))
      ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [2]
  proof
    let x be real;
    assume (s:real->bool) (x:real) [3];
    assume !(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) =
               (q:real->real) (x:real) [4];
    assume ~((k:num) = 0) [5];
    assume (EVEN:num->bool) (k:num) [6];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [7];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (real_lt:real->real->bool) (x:real)
                   ((real_of_num:num->real)0) [8];
    (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
         ((p:real->real) (x:real)) =
         (q:real->real) (x:real))
    ==> ~((k:num) = 0)
    ==> (EVEN:num->bool) (k:num)
    ==> (p:real->real) (x:real) = (real_of_num:num->real)0
    ==> (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)
    ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [9]
    proof
      assume !(x:real).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) (k:num))
                 ((p:real->real) (x:real)) =
                 (q:real->real) (x:real) [10];
      assume ~((k:num) = 0) [11];
      assume (EVEN:num->bool) (k:num) [12];
      assume (p:real->real) (x:real) = (real_of_num:num->real)0 [13];
      assume (real_lt:real->real->bool) (x:real)
             ((real_of_num:num->real)0) [14];
      (q:real->real) (x:real) =
      (real_mul:real->real->real)
      ((real_pow:real->num->real) (x:real) (k:num))
      ((p:real->real) (x:real))
      ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [15]
      proof
        assume (q:real->real) (x:real) =
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) [16];
        (real_mul:real->real->real)
        ((real_pow:real->num->real) (x:real) (k:num))
        ((real_of_num:num->real)0) =
        (real_of_num:num->real)0 [17]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [REAL_MUL_GT; REAL_MUL_LT; real_gt; REAL_ENTIRE]),14,13,12,11,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),14,13,12,11,16,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM ((o) ((o) ASSUME_TAC (ISPEC rx)) GSYM)),14,13,12,11,10,15;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> RULE_ASSUM_TAC (fun y -> try MATCH_MP y x with | _ -> y))),8,7,6,5,4,3,9;
  (!(x:real).
       (s:real->bool) (x:real)
       ==> (real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0))
  ==> (!(x:real).
           (s:real->bool) (x:real)
           ==> (p:real->real) (x:real) = (real_of_num:num->real)0)
  ==> (EVEN:num->bool) (k:num)
  ==> ~((k:num) = 0)
  ==> (!(x:real).
           (real_mul:real->real->real)
           ((real_pow:real->num->real) (x:real) (k:num))
           ((p:real->real) (x:real)) =
           (q:real->real) (x:real))
  ==> (!(x:real).
           (s:real->bool) (x:real)
           ==> (q:real->real) (x:real) = (real_of_num:num->real)0) [18]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interpsign; REAL_ADD_LID; REAL_MUL_RID]),18;
|miz}))]);;
(* }}} *)

let factor_neg_odd_pos = prove_by_refinement(
  `interpsign s (\x. &0 + x * &1) Neg ==> interpsign s p Pos ==> ODD k ==> ~(k = 0) ==>
   (!x. x pow k * p x = q x) ==> interpsign s q Neg`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/main_thms.ml:203:4:factor_neg_odd_pos:0", {miz|parameter k be num;
parameter p q be real->real;
parameter s be real->bool;
(interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
(\(x:real).
     (real_add:real->real->real) ((real_of_num:num->real)0)
     ((real_mul:real->real->real) (x:real) ((real_of_num:num->real)1)))
(Neg:sign)
==> (interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
    (p:real->real)
    (Pos:sign)
==> (ODD:num->bool) (k:num)
==> ~((k:num) = 0)
==> (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
         ((p:real->real) (x:real)) =
         (q:real->real) (x:real))
==> (interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
    (q:real->real)
    (Neg:sign) [1]
proof
  !(x:real).
      (s:real->bool) (x:real)
      ==> (!(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) =
               (q:real->real) (x:real))
      ==> ~((k:num) = 0)
      ==> (ODD:num->bool) (k:num)
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
                   ((real_of_num:num->real)0))
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (real_lt:real->real->bool) (x:real)
                   ((real_of_num:num->real)0))
      ==> (real_lt:real->real->bool) ((q:real->real) (x:real))
          ((real_of_num:num->real)0) [2]
  proof
    let x be real;
    assume (s:real->bool) (x:real) [3];
    assume !(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) =
               (q:real->real) (x:real) [4];
    assume ~((k:num) = 0) [5];
    assume (ODD:num->bool) (k:num) [6];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
                   ((real_of_num:num->real)0) [7];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (real_lt:real->real->bool) (x:real)
                   ((real_of_num:num->real)0) [8];
    (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
         ((p:real->real) (x:real)) =
         (q:real->real) (x:real))
    ==> ~((k:num) = 0)
    ==> (ODD:num->bool) (k:num)
    ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0)
    ==> (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)
    ==> (real_lt:real->real->bool) ((q:real->real) (x:real))
        ((real_of_num:num->real)0) [9]
    proof
      assume !(x:real).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) (k:num))
                 ((p:real->real) (x:real)) =
                 (q:real->real) (x:real) [10];
      assume ~((k:num) = 0) [11];
      assume (ODD:num->bool) (k:num) [12];
      assume (real_gt:real->real->bool) ((p:real->real) (x:real))
             ((real_of_num:num->real)0) [13];
      assume (real_lt:real->real->bool) (x:real)
             ((real_of_num:num->real)0) [14];
      (q:real->real) (x:real) =
      (real_mul:real->real->real)
      ((real_pow:real->num->real) (x:real) (k:num))
      ((p:real->real) (x:real))
      ==> (real_lt:real->real->bool) ((q:real->real) (x:real))
          ((real_of_num:num->real)0) [15]
      proof
        assume (q:real->real) (x:real) =
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) [16];
        (real_lt:real->real->bool)
        ((real_pow:real->num->real) (x:real) (k:num))
        ((real_of_num:num->real)0) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((p:real->real) (x:real)) [17]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_POW_LT; real_gt; PARITY_POW_LT]),14,13,12,11,16;
        (real_lt:real->real->bool)
        ((real_pow:real->num->real) (x:real) (k:num))
        ((real_of_num:num->real)0) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((p:real->real) (x:real)) \/
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) (x:real) (k:num)) /\
        (real_lt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISJ1_TAC),14,13,12,11,16,17;
        (real_lt:real->real->bool)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
        ((p:real->real) (x:real)))
        ((real_of_num:num->real)0) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_GT; REAL_MUL_LT; real_gt; REAL_ENTIRE]),14,13,12,11,16,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),14,13,12,11,16,19;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM ((o) ((o) ASSUME_TAC (ISPEC rx)) GSYM)),14,13,12,11,10,15;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> RULE_ASSUM_TAC (fun y -> try MATCH_MP y x with | _ -> y))),8,7,6,5,4,3,9;
  (!(x:real).
       (s:real->bool) (x:real)
       ==> (real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0))
  ==> (!(x:real).
           (s:real->bool) (x:real)
           ==> (real_gt:real->real->bool) ((p:real->real) (x:real))
               ((real_of_num:num->real)0))
  ==> (ODD:num->bool) (k:num)
  ==> ~((k:num) = 0)
  ==> (!(x:real).
           (real_mul:real->real->real)
           ((real_pow:real->num->real) (x:real) (k:num))
           ((p:real->real) (x:real)) =
           (q:real->real) (x:real))
  ==> (!(x:real).
           (s:real->bool) (x:real)
           ==> (real_lt:real->real->bool) ((q:real->real) (x:real))
               ((real_of_num:num->real)0)) [20]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interpsign; REAL_ADD_LID; REAL_MUL_RID]),20;
|miz}))]);;
(* }}} *)

let factor_neg_odd_neg = prove_by_refinement(
  `interpsign s (\x. &0 + x * &1) Neg ==> interpsign s p Neg ==> ODD k ==> ~(k = 0) ==>
   (!x. x pow k * p x = q x) ==> interpsign s q Pos`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/main_thms.ml:219:4:factor_neg_odd_neg:0", {miz|parameter k be num;
parameter p q be real->real;
parameter s be real->bool;
(interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
(\(x:real).
     (real_add:real->real->real) ((real_of_num:num->real)0)
     ((real_mul:real->real->real) (x:real) ((real_of_num:num->real)1)))
(Neg:sign)
==> (interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
    (p:real->real)
    (Neg:sign)
==> (ODD:num->bool) (k:num)
==> ~((k:num) = 0)
==> (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
         ((p:real->real) (x:real)) =
         (q:real->real) (x:real))
==> (interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
    (q:real->real)
    (Pos:sign) [1]
proof
  !(x:real).
      (s:real->bool) (x:real)
      ==> (!(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) =
               (q:real->real) (x:real))
      ==> ~((k:num) = 0)
      ==> (ODD:num->bool) (k:num)
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
                   ((real_of_num:num->real)0))
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (real_lt:real->real->bool) (x:real)
                   ((real_of_num:num->real)0))
      ==> (real_gt:real->real->bool) ((q:real->real) (x:real))
          ((real_of_num:num->real)0) [2]
  proof
    let x be real;
    assume (s:real->bool) (x:real) [3];
    assume !(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) =
               (q:real->real) (x:real) [4];
    assume ~((k:num) = 0) [5];
    assume (ODD:num->bool) (k:num) [6];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
                   ((real_of_num:num->real)0) [7];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (real_lt:real->real->bool) (x:real)
                   ((real_of_num:num->real)0) [8];
    (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
         ((p:real->real) (x:real)) =
         (q:real->real) (x:real))
    ==> ~((k:num) = 0)
    ==> (ODD:num->bool) (k:num)
    ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0)
    ==> (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)
    ==> (real_gt:real->real->bool) ((q:real->real) (x:real))
        ((real_of_num:num->real)0) [9]
    proof
      assume !(x:real).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) (k:num))
                 ((p:real->real) (x:real)) =
                 (q:real->real) (x:real) [10];
      assume ~((k:num) = 0) [11];
      assume (ODD:num->bool) (k:num) [12];
      assume (real_lt:real->real->bool) ((p:real->real) (x:real))
             ((real_of_num:num->real)0) [13];
      assume (real_lt:real->real->bool) (x:real)
             ((real_of_num:num->real)0) [14];
      (q:real->real) (x:real) =
      (real_mul:real->real->real)
      ((real_pow:real->num->real) (x:real) (k:num))
      ((p:real->real) (x:real))
      ==> (real_gt:real->real->bool) ((q:real->real) (x:real))
          ((real_of_num:num->real)0) [15]
      proof
        assume (q:real->real) (x:real) =
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) [16];
        (real_lt:real->real->bool)
        ((real_pow:real->num->real) (x:real) (k:num))
        ((real_of_num:num->real)0) /\
        (real_lt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0) [17]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (ASM_MESON_TAC [REAL_POW_LT; real_gt; PARITY_POW_LT]),14,13,12,11,16;
        (real_lt:real->real->bool)
        ((real_pow:real->num->real) (x:real) (k:num))
        ((real_of_num:num->real)0) /\
        (real_lt:real->real->bool) ((p:real->real) (x:real))
        ((real_of_num:num->real)0) \/
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((real_pow:real->num->real) (x:real) (k:num)) /\
        (real_lt:real->real->bool) ((real_of_num:num->real)0)
        ((p:real->real) (x:real)) [18]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (DISJ1_TAC),14,13,12,11,16,17;
        (real_gt:real->real->bool)
        ((real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
        ((p:real->real) (x:real)))
        ((real_of_num:num->real)0) [19]
          by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (REWRITE_TAC [REAL_MUL_GT; REAL_MUL_LT; real_gt; REAL_ENTIRE]),14,13,12,11,16,18;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),14,13,12,11,16,19;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM ((o) ((o) ASSUME_TAC (ISPEC rx)) GSYM)),14,13,12,11,10,15;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> RULE_ASSUM_TAC (fun y -> try MATCH_MP y x with | _ -> y))),8,7,6,5,4,3,9;
  (!(x:real).
       (s:real->bool) (x:real)
       ==> (real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0))
  ==> (!(x:real).
           (s:real->bool) (x:real)
           ==> (real_lt:real->real->bool) ((p:real->real) (x:real))
               ((real_of_num:num->real)0))
  ==> (ODD:num->bool) (k:num)
  ==> ~((k:num) = 0)
  ==> (!(x:real).
           (real_mul:real->real->real)
           ((real_pow:real->num->real) (x:real) (k:num))
           ((p:real->real) (x:real)) =
           (q:real->real) (x:real))
  ==> (!(x:real).
           (s:real->bool) (x:real)
           ==> (real_gt:real->real->bool) ((q:real->real) (x:real))
               ((real_of_num:num->real)0)) [20]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interpsign; REAL_ADD_LID; REAL_MUL_RID]),20;
|miz}))]);;
(* }}} *)

let factor_neg_odd_zero = prove_by_refinement(
  `interpsign s (\x. &0 + x * &1) Neg ==> interpsign s p Zero ==> ODD k ==> ~(k = 0) ==>
   (!x. x pow k * p x = q x) ==> interpsign s q Zero`,
(* {{{ Proof *)
[(Miz3_inline.tactic ("@binding:Rqe/main_thms.ml:235:4:factor_neg_odd_zero:0", {miz|parameter k be num;
parameter p q be real->real;
parameter s be real->bool;
(interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
(\(x:real).
     (real_add:real->real->real) ((real_of_num:num->real)0)
     ((real_mul:real->real->real) (x:real) ((real_of_num:num->real)1)))
(Neg:sign)
==> (interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
    (p:real->real)
    (Zero:sign)
==> (ODD:num->bool) (k:num)
==> ~((k:num) = 0)
==> (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
         ((p:real->real) (x:real)) =
         (q:real->real) (x:real))
==> (interpsign:(real->bool)->(real->real)->sign->bool) (s:real->bool)
    (q:real->real)
    (Zero:sign) [1]
proof
  !(x:real).
      (s:real->bool) (x:real)
      ==> (!(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) =
               (q:real->real) (x:real))
      ==> ~((k:num) = 0)
      ==> (ODD:num->bool) (k:num)
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (p:real->real) (x:real) = (real_of_num:num->real)0)
      ==> (!(x:real).
               (s:real->bool) (x:real)
               ==> (real_lt:real->real->bool) (x:real)
                   ((real_of_num:num->real)0))
      ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [2]
  proof
    let x be real;
    assume (s:real->bool) (x:real) [3];
    assume !(x:real).
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) =
               (q:real->real) (x:real) [4];
    assume ~((k:num) = 0) [5];
    assume (ODD:num->bool) (k:num) [6];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (p:real->real) (x:real) = (real_of_num:num->real)0 [7];
    assume !(x:real).
               (s:real->bool) (x:real)
               ==> (real_lt:real->real->bool) (x:real)
                   ((real_of_num:num->real)0) [8];
    (!(x:real).
         (real_mul:real->real->real)
         ((real_pow:real->num->real) (x:real) (k:num))
         ((p:real->real) (x:real)) =
         (q:real->real) (x:real))
    ==> ~((k:num) = 0)
    ==> (ODD:num->bool) (k:num)
    ==> (p:real->real) (x:real) = (real_of_num:num->real)0
    ==> (real_lt:real->real->bool) (x:real) ((real_of_num:num->real)0)
    ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [9]
    proof
      assume !(x:real).
                 (real_mul:real->real->real)
                 ((real_pow:real->num->real) (x:real) (k:num))
                 ((p:real->real) (x:real)) =
                 (q:real->real) (x:real) [10];
      assume ~((k:num) = 0) [11];
      assume (ODD:num->bool) (k:num) [12];
      assume (p:real->real) (x:real) = (real_of_num:num->real)0 [13];
      assume (real_lt:real->real->bool) (x:real)
             ((real_of_num:num->real)0) [14];
      (q:real->real) (x:real) =
      (real_mul:real->real->real)
      ((real_pow:real->num->real) (x:real) (k:num))
      ((p:real->real) (x:real))
      ==> (q:real->real) (x:real) = (real_of_num:num->real)0 [15]
      proof
        assume (q:real->real) (x:real) =
               (real_mul:real->real->real)
               ((real_pow:real->num->real) (x:real) (k:num))
               ((p:real->real) (x:real)) [16];
        (real_mul:real->real->real)
        ((real_pow:real->num->real) (x:real) (k:num))
        ((real_of_num:num->real)0) =
        (real_of_num:num->real)0 [17]
          by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""] (REWRITE_TAC [REAL_MUL_GT; REAL_MUL_LT; real_gt; REAL_ENTIRE]),14,13,12,11,16;
      qed
        by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (ASM_REWRITE_TAC []),14,13,12,11,16,17;
    qed
      by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""] 1 (POP_ASSUM ((o) ((o) ASSUME_TAC (ISPEC rx)) GSYM)),14,13,12,11,10,15;
  qed
    by MIZ3_HOL_BRANCHES [""; ""; ""; ""; ""; ""] 1 (POP_ASSUM (fun x -> RULE_ASSUM_TAC (fun y -> try MATCH_MP y x with | _ -> y))),8,7,6,5,4,3,9;
  (!(x:real).
       (s:real->bool) (x:real)
       ==> (real_lt:real->real->bool) (x:real)
           ((real_of_num:num->real)0))
  ==> (!(x:real).
           (s:real->bool) (x:real)
           ==> (p:real->real) (x:real) = (real_of_num:num->real)0)
  ==> (ODD:num->bool) (k:num)
  ==> ~((k:num) = 0)
  ==> (!(x:real).
           (real_mul:real->real->real)
           ((real_pow:real->num->real) (x:real) (k:num))
           ((p:real->real) (x:real)) =
           (q:real->real) (x:real))
  ==> (!(x:real).
           (s:real->bool) (x:real)
           ==> (q:real->real) (x:real) = (real_of_num:num->real)0) [18]
    by MIZ3_HOL_BRANCHES [] 1 (REPEAT STRIP_TAC),2;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [interpsign; REAL_ADD_LID; REAL_MUL_RID]),18;
|miz}))]);;
(* }}} *)

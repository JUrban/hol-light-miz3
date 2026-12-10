let empty_mat = prove_by_refinement(
   `interpmat [] [] [[]]`,
(* {{{ Proof *)

[
  REWRITE_TAC[interpmat;ROL_EMPTY;interpsigns;ALL2;partition_line];
]);;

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

[
  LIST_INDUCT_TAC;
  REWRITE_TAC[LENGTH];
  ARITH_TAC;
  ARITH_TAC;
]);;

(* }}} *)

let main_lem001 = prove_by_refinement(
  `x <> &0 ==> (LAST l = x) ==> LAST l <> &0`,
[MESON_TAC[]]);;

let main_lem002 = prove_by_refinement(
  `(x <> y ==> x <> y) /\
   (x < y ==> x <> y) /\
   (x > y ==> x <> y) /\
   (~(x >= y) ==> x <> y) /\
   (~(x <= y) ==> x <> y) /\
   (~(x = y) ==> x <> y)`,
(* {{{ Proof *)

[
  REWRITE_TAC[NEQ] THEN REAL_ARITH_TAC
]);;

(* }}} *)

let factor_pos_pos = prove_by_refinement(
  `interpsign s (\x. &0 + x * &1) Pos ==> interpsign s p Pos ==>
   (!x. x pow k * p x = q x) ==> interpsign s q Pos`,
(* {{{ Proof *)
[
  REWRITE_TAC[interpsign;REAL_ADD_LID;REAL_MUL_RID;];
  REPEAT STRIP_TAC;
  POP_ASSUM (fun x -> (RULE_ASSUM_TAC (fun y -> try MATCH_MP y x with _ -> y)));
  POP_ASSUM (ASSUME_TAC o ISPEC rx o GSYM);
  ASM_REWRITE_TAC[];
  REWRITE_TAC[REAL_MUL_GT;real_gt];
  DISJ2_TAC;
  ASM_MESON_TAC[REAL_POW_LT;real_gt];
]);;
(* }}} *)

let factor_pos_neg = prove_by_refinement(
  `interpsign s (\x. &0 + x * &1) Pos ==> interpsign s p Neg ==>
   (!x. x pow k * p x = q x) ==> interpsign s q Neg`,
(* {{{ Proof *)
[
  REWRITE_TAC[interpsign;REAL_ADD_LID;REAL_MUL_RID;];
  REPEAT STRIP_TAC;
  POP_ASSUM (fun x -> (RULE_ASSUM_TAC (fun y -> try MATCH_MP y x with _ -> y)));
  POP_ASSUM (ASSUME_TAC o ISPEC rx o GSYM);
  ASM_REWRITE_TAC[];
  REWRITE_TAC[REAL_MUL_LT;real_gt];
  DISJ2_TAC;
  ASM_MESON_TAC[REAL_POW_LT;real_gt];
]);;
(* }}} *)

let factor_pos_zero = prove_by_refinement(
  `interpsign s (\x. &0 + x * &1) Pos ==> interpsign s p Zero ==>
   (!x. x pow k * p x = q x) ==> interpsign s q Zero`,
(* {{{ Proof *)
[
  REWRITE_TAC[interpsign;REAL_ADD_LID;REAL_MUL_RID;];
  REPEAT STRIP_TAC;
  POP_ASSUM (fun x -> (RULE_ASSUM_TAC (fun y -> try MATCH_MP y x with _ -> y)));
  POP_ASSUM (ASSUME_TAC o ISPEC rx o GSYM);
  ASM_REWRITE_TAC[];
  REWRITE_TAC[REAL_MUL_LT;REAL_ENTIRE;real_gt];
]);;
(* }}} *)

let factor_zero_pos = prove_by_refinement(
  `interpsign s (\x. &0 + x * &1) Zero ==> interpsign s p Pos ==> ~(k = 0) ==>
   (!x. x pow k * p x = q x) ==> interpsign s q Zero`,
(* {{{ Proof *)
[
  REWRITE_TAC[interpsign;REAL_ADD_LID;REAL_MUL_RID;];
  REPEAT STRIP_TAC;
  POP_ASSUM (fun x -> (RULE_ASSUM_TAC (fun y -> try MATCH_MP y x with _ -> y)));
  POP_ASSUM (ASSUME_TAC o ISPEC rx o GSYM);
  ASM_REWRITE_TAC[];
  REWRITE_TAC[REAL_MUL_GT;REAL_MUL_LT;REAL_ENTIRE];
  DISJ1_TAC;
  ASM_MESON_TAC[POW_0;num_CASES;];
]);;
(* }}} *)

let factor_zero_neg = prove_by_refinement(
  `interpsign s (\x. &0 + x * &1) Zero ==> interpsign s p Neg ==> ~(k = 0) ==>
   (!x. x pow k * p x = q x) ==> interpsign s q Zero`,
(* {{{ Proof *)
[
  REWRITE_TAC[interpsign;REAL_ADD_LID;REAL_MUL_RID;];
  REPEAT STRIP_TAC;
  POP_ASSUM (fun x -> (RULE_ASSUM_TAC (fun y -> try MATCH_MP y x with _ -> y)));
  POP_ASSUM (ASSUME_TAC o ISPEC rx o GSYM);
  ASM_REWRITE_TAC[];
  REWRITE_TAC[REAL_MUL_GT;REAL_MUL_LT;REAL_ENTIRE];
  DISJ1_TAC;
  ASM_MESON_TAC[POW_0;num_CASES;];
]);;
(* }}} *)

let factor_zero_zero = prove_by_refinement(
  `interpsign s (\x. &0 + x * &1) Zero ==> interpsign s p Zero ==> ~(k = 0) ==>
   (!x. x pow k * p x = q x) ==> interpsign s q Zero`,
(* {{{ Proof *)
[
  REWRITE_TAC[interpsign;REAL_ADD_LID;REAL_MUL_RID;];
  REPEAT STRIP_TAC;
  POP_ASSUM (fun x -> (RULE_ASSUM_TAC (fun y -> try MATCH_MP y x with _ -> y)));
  POP_ASSUM (ASSUME_TAC o ISPEC rx o GSYM);
  ASM_REWRITE_TAC[];
  REAL_ARITH_TAC;
]);;
(* }}} *)

let factor_neg_even_pos = prove_by_refinement(
  `interpsign s (\x. &0 + x * &1) Neg ==> interpsign s p Pos ==> EVEN k ==> ~(k = 0) ==>
   (!x. x pow k * p x = q x) ==> interpsign s q Pos`,
(* {{{ Proof *)
[
  REWRITE_TAC[interpsign;REAL_ADD_LID;REAL_MUL_RID;];
  REPEAT STRIP_TAC;
  POP_ASSUM (fun x -> (RULE_ASSUM_TAC (fun y -> try MATCH_MP y x with _ -> y)));
  POP_ASSUM (ASSUME_TAC o ISPEC rx o GSYM);
  ASM_REWRITE_TAC[];
  REWRITE_TAC[REAL_MUL_GT;REAL_MUL_LT;real_gt];
  DISJ2_TAC;
  ASM_MESON_TAC[REAL_POW_LT;real_gt;PARITY_POW_LT];
]);;
(* }}} *)

let factor_neg_even_neg = prove_by_refinement(
  `interpsign s (\x. &0 + x * &1) Neg ==> interpsign s p Neg ==> EVEN k ==> ~(k = 0) ==>
   (!x. x pow k * p x = q x) ==> interpsign s q Neg`,
(* {{{ Proof *)
[
  REWRITE_TAC[interpsign;REAL_ADD_LID;REAL_MUL_RID;];
  REPEAT STRIP_TAC;
  POP_ASSUM (fun x -> (RULE_ASSUM_TAC (fun y -> try MATCH_MP y x with _ -> y)));
  POP_ASSUM (ASSUME_TAC o ISPEC rx o GSYM);
  ASM_REWRITE_TAC[];
  REWRITE_TAC[REAL_MUL_GT;REAL_MUL_LT;real_gt];
  DISJ2_TAC;
  ASM_MESON_TAC[REAL_POW_LT;real_gt;PARITY_POW_LT];
]);;
(* }}} *)

let factor_neg_even_zero = prove_by_refinement(
  `interpsign s (\x. &0 + x * &1) Neg ==> interpsign s p Zero ==> EVEN k ==> ~(k = 0) ==>
   (!x. x pow k * p x = q x) ==> interpsign s q Zero`,
(* {{{ Proof *)
[
  REWRITE_TAC[interpsign;REAL_ADD_LID;REAL_MUL_RID;];
  REPEAT STRIP_TAC;
  POP_ASSUM (fun x -> (RULE_ASSUM_TAC (fun y -> try MATCH_MP y x with _ -> y)));
  POP_ASSUM (ASSUME_TAC o ISPEC rx o GSYM);
  ASM_REWRITE_TAC[];
  REWRITE_TAC[REAL_MUL_GT;REAL_MUL_LT;real_gt;REAL_ENTIRE];
]);;
(* }}} *)

let factor_neg_odd_pos = prove_by_refinement(
  `interpsign s (\x. &0 + x * &1) Neg ==> interpsign s p Pos ==> ODD k ==> ~(k = 0) ==>
   (!x. x pow k * p x = q x) ==> interpsign s q Neg`,
(* {{{ Proof *)
[
  REWRITE_TAC[interpsign;REAL_ADD_LID;REAL_MUL_RID;];
  REPEAT STRIP_TAC;
  POP_ASSUM (fun x -> (RULE_ASSUM_TAC (fun y -> try MATCH_MP y x with _ -> y)));
  POP_ASSUM (ASSUME_TAC o ISPEC rx o GSYM);
  ASM_REWRITE_TAC[];
  REWRITE_TAC[REAL_MUL_GT;REAL_MUL_LT;real_gt;REAL_ENTIRE];
  DISJ1_TAC;
  ASM_MESON_TAC[REAL_POW_LT;real_gt;PARITY_POW_LT];
]);;
(* }}} *)

let factor_neg_odd_neg = prove_by_refinement(
  `interpsign s (\x. &0 + x * &1) Neg ==> interpsign s p Neg ==> ODD k ==> ~(k = 0) ==>
   (!x. x pow k * p x = q x) ==> interpsign s q Pos`,
(* {{{ Proof *)
[
  REWRITE_TAC[interpsign;REAL_ADD_LID;REAL_MUL_RID;];
  REPEAT STRIP_TAC;
  POP_ASSUM (fun x -> (RULE_ASSUM_TAC (fun y -> try MATCH_MP y x with _ -> y)));
  POP_ASSUM (ASSUME_TAC o ISPEC rx o GSYM);
  ASM_REWRITE_TAC[];
  REWRITE_TAC[REAL_MUL_GT;REAL_MUL_LT;real_gt;REAL_ENTIRE];
  DISJ1_TAC;
  ASM_MESON_TAC[REAL_POW_LT;real_gt;PARITY_POW_LT];
]);;
(* }}} *)

let factor_neg_odd_zero = prove_by_refinement(
  `interpsign s (\x. &0 + x * &1) Neg ==> interpsign s p Zero ==> ODD k ==> ~(k = 0) ==>
   (!x. x pow k * p x = q x) ==> interpsign s q Zero`,
(* {{{ Proof *)
[
  REWRITE_TAC[interpsign;REAL_ADD_LID;REAL_MUL_RID;];
  REPEAT STRIP_TAC;
  POP_ASSUM (fun x -> (RULE_ASSUM_TAC (fun y -> try MATCH_MP y x with _ -> y)));
  POP_ASSUM (ASSUME_TAC o ISPEC rx o GSYM);
  ASM_REWRITE_TAC[];
  REWRITE_TAC[REAL_MUL_GT;REAL_MUL_LT;real_gt;REAL_ENTIRE];
]);;
(* }}} *)
